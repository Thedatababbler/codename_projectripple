"""Single-writer, transactional research state and append-only event history."""
import contextlib
import fcntl
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import time


def encode(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), sort_keys=True)


def digest(value):
    return hashlib.sha256(encode(value).encode()).hexdigest()


def durable(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    with tmp.open("wb") as f:
        f.write(value if isinstance(value, bytes) else encode(value).encode())
        f.flush()
        os.fsync(f.fileno())
    tmp.replace(path)
    fd = os.open(path.parent, os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


@contextlib.contextmanager
def writer(folder):
    with (folder / ".lock").open("a") as f:
        try:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as e:
            raise RuntimeError("This run already has a writer") from e
        yield


class Store:
    def __init__(self, folder):
        self.folder = Path(folder)
        self.db = sqlite3.connect(self.folder / "state.sqlite")
        self.db.execute("PRAGMA journal_mode=WAL")
        self.db.execute("PRAGMA synchronous=FULL")
        self.db.execute("CREATE TABLE IF NOT EXISTS snapshot(id INTEGER PRIMARY KEY CHECK(id=1), data TEXT NOT NULL)")
        self.db.execute("CREATE TABLE IF NOT EXISTS events(seq INTEGER PRIMARY KEY, key TEXT UNIQUE, time REAL, kind TEXT, data TEXT)")

    def state(self):
        return json.loads(self.db.execute("SELECT data FROM snapshot WHERE id=1").fetchone()[0])

    def initialize(self, state):
        with self.db:
            self.db.execute("INSERT INTO snapshot VALUES(1,?)", (encode(state),))

    def change(self, key, kind, transform):
        with self.db:
            self.db.execute("BEGIN IMMEDIATE")
            if self.db.execute("SELECT 1 FROM events WHERE key=?", (key,)).fetchone():
                return False
            s = self.state()
            detail = transform(s)
            self.db.execute("UPDATE snapshot SET data=? WHERE id=1", (encode(s),))
            self.db.execute("INSERT INTO events(key,time,kind,data) VALUES(?,?,?,?)",
                            (key, time.time(), kind, encode(detail)))
        return True

    def sequence(self):
        return self.db.execute("SELECT coalesce(max(seq),0) FROM events").fetchone()[0]

    def events(self):
        return [dict(seq=n, key=key, time=t, event=k, data=json.loads(d)) for n,key,t,k,d in
                self.db.execute("SELECT seq,key,time,kind,data FROM events ORDER BY seq")]
