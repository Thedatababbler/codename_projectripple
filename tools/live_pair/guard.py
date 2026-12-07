"""Exec Lean with read-only Landlock visibility and no network on Linux x86_64/aarch64."""
import ctypes as c
import errno
import os
from pathlib import Path
import platform
import resource
import sys


def check(value):
    if value < 0:
        raise OSError(c.get_errno(), os.strerror(c.get_errno()))
    return value


def restrict(lean, workspace):
    if platform.system() != "Linux" or platform.machine() not in {"x86_64", "aarch64"}:
        raise RuntimeError("The isolated Lean worker requires Linux x86_64 or aarch64 with Landlock.")
    libc = c.CDLL(None, use_errno=True)
    sec = c.CDLL("libseccomp.so.2", use_errno=True)
    abi = check(libc.syscall(444, 0, 0, 1))
    if abi < 3:
        raise RuntimeError("Landlock ABI 3 or newer required")
    # ABI 3 filesystem rights through TRUNCATE. Only grant read/execute rules below.
    mask = c.c_uint64((1 << 15) - 1)
    rules = check(libc.syscall(444, c.byref(mask), c.sizeof(mask), 0))

    class Beneath(c.Structure):
        _pack_ = 1
        _fields_ = [("access", c.c_uint64), ("fd", c.c_int)]

    loaders = [path.resolve() for path in Path("/lib").glob("*/ld-linux*.so*")]
    for path, rights in [(loader, 5) for loader in loaders] + [(lean, 5), (lean.parent.parent / "lib", 12),
                         (Path("/usr/lib"), 12), (Path("/lib64").resolve(), 12),
                         (Path("/dev/urandom"), 4), (Path("/etc/ld.so.cache"), 4), (workspace, 12)]:
        if path.exists():
            fd = os.open(path, os.O_PATH | os.O_CLOEXEC)
            check(libc.syscall(445, rules, 1, c.byref(Beneath(rights, fd)), 0))
            os.close(fd)
    check(libc.prctl(38, 1, 0, 0, 0))  # PR_SET_NO_NEW_PRIVS
    check(libc.syscall(446, rules, 0))
    os.close(rules)
    sec.seccomp_init.restype = c.c_void_p
    ctx = c.c_void_p(sec.seccomp_init(0x7fff0000))  # SCMP_ACT_ALLOW
    if not ctx:
        raise MemoryError("seccomp_init")
    for name in ("socket socketpair ptrace process_vm_readv process_vm_writev pidfd_getfd "
                 "open_by_handle_at io_uring_setup mount umount2 unshare setns bpf "
                 "perf_event_open keyctl add_key request_key").split():
        nr = sec.seccomp_syscall_resolve_name(name.encode())
        if nr >= 0:
            check(sec.seccomp_rule_add(ctx, 0x50000 | errno.EPERM, nr, 0))
    check(sec.seccomp_load(ctx))
    sec.seccomp_release(ctx)
    resource.setrlimit(resource.RLIMIT_CPU, (28, 29))
    resource.setrlimit(resource.RLIMIT_FSIZE, (2 << 20, 2 << 20))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


if __name__ == "__main__":
    binary = Path(sys.argv[1]).resolve(strict=True)
    restrict(binary, Path.cwd())
    os.execve(binary, [str(binary), *sys.argv[2:]], {"LEAN_PATH": ".", "LANG": "C.UTF-8"})
