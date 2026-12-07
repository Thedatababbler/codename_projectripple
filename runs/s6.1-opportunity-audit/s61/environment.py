"""Versioned S6.1 research entry. The frozen S6 runtime stays reproducible."""
from contextlib import contextmanager
from unittest.mock import patch
from s6 import live
from s6.domain import task_header as original_header

def task_header(task):
    lines = original_header(task).splitlines(keepends=True)
    return ''.join('@[expose] public ' + line if line.startswith('def ') else 'public ' + line if line.startswith('abbrev ') else line for line in lines)

@contextmanager
def installed(task, order):
    with patch.object(live, 'task_header', task_header), live.installed(task, order):
        yield

def lean_action(task, folder, state, job):
    """Same researcher-facing action dispatcher used by the installed controller."""
    from s42 import engine
    with installed(task, ('P', 'L')):
        return engine.action(folder, state, job, job['action']['name'], job['action']['args'])
