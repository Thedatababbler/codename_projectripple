"""Bounded isolated process for a research branch's Python or exact two-column oracle."""
import collections
import ctypes
import functools
import itertools
import json
import math
import os
from pathlib import Path
import random
import resource
import sys
import time
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
sys.path.insert(0,str(here.parent/"live_pair"))
sys.path.insert(0,str(here.parents[1]/"Ripple_S3_Research_Kit"))
from guard import restrict
from check_matrix import check_witness, enumerate_extensions
from certificates import two_columns, labels, threshold_search

def main():
    args=json.load(sys.stdin)
    sec=ctypes.CDLL("libseccomp.so.2")
    restrict(Path(sys.executable).resolve(),Path.cwd())
    sec.seccomp_init.restype=ctypes.c_void_p
    ctx=ctypes.c_void_p(sec.seccomp_init(0x7fff0000))
    for name in (b"clone",b"clone3",b"fork",b"vfork",b"execve",b"execveat",b"kill",b"tgkill",b"tkill",b"setsid",b"setpgid"):
        nr=sec.seccomp_syscall_resolve_name(name)
        if nr>=0 and sec.seccomp_rule_add(ctx,0x50000|1,nr,0):raise RuntimeError("worker filter")
    if sec.seccomp_load(ctx):raise RuntimeError("worker filter")
    resource.setrlimit(resource.RLIMIT_FSIZE,(512*1024,512*1024))
    resource.setrlimit(resource.RLIMIT_CPU,(10,11))
    resource.setrlimit(resource.RLIMIT_AS,(350<<20,350<<20))
    if args["op"]=="threshold":
        start=time.process_time(); rows=[]
        for idx in args["remove_sets"]:
            base=[c for i,c in enumerate(args["base"],1) if i not in idx]
            try: r=threshold_search(base,args["slots"],args["target"],start+8.5)
            except TimeoutError: break
            rows.append({**r,"removed":idx})
        result={"cases":rows,"unresolved":args["remove_sets"][len(rows):]}
    elif args["op"]=="pair_family":
        b=args["base"]; result=[two_columns(b[:i-1]+b[i:]) for i in args["remove_each"]] if args["remove_each"] else [two_columns(b)]
    elif args["op"]=="pair":
        result=two_columns(args["base"])
    else:
        scope=dict(seed=args["seed"],itertools=itertools,math=math,random=random,collections=collections,
                   functools=functools,time=time,check_witness=check_witness,enumerate_extensions=enumerate_extensions,
                   labels=labels)
        exec(args["code"],scope)
        result=scope["result"]
    print(json.dumps(result,ensure_ascii=False))
if __name__=="__main__": main()
