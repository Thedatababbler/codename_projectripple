"""Verify frozen inputs before loading a prior runner's versioned Python package."""
from pathlib import Path
import sys
from s3.model import ROOT,read,sha

def verify(run):
    pins=read(run/"freeze.json")["files"];folder=run/"frozen-code";used={}
    for name,expected in pins.items():
        path=Path(name)
        if path.parent==ROOT/"tools/s42" or path==ROOT/"tools/s42_run.py":
            actual=folder/path.relative_to(ROOT/"tools")
        else:actual=path
        if sha(actual)!=expected:raise ValueError("hash mismatch in frozen input: "+name)
        used[name]=str(actual)
    package=folder/"s42"
    if any(str(ROOT/"tools/s42"/f.name) not in pins for f in package.glob("*.py")):raise ValueError("unexpected Python file in archive")
    return used
def activate(run):
    verify(run);sys.path.insert(0,str(run/"frozen-code"))
