"""Independent post-run replay; no model calls or inter-condition transfers."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import shutil
import tempfile
import time

from live_pair.workspace import audited,lean_binary
from s1.materials import verify
from s3.model import OUT,PUB,KIT,LIMITS,ROOT,read,write,sha
from s3.toolbox import MASKS, row_check

@lru_cache(maxsize=64)
def tables(base):
    # Superset zeta transform gives the number of existing columns covering every subset.
    ct=[0]*8192
    for c in base:ct[c]+=1
    for bit in (1<<i for i in range(13)):
        for m in range(8192):
            if not m & bit:ct[m]+=ct[m|bit]
    one=bytearray(8192);two=bytearray(8192)
    for m in range(8192):
        if m.bit_count()==3:
            assert ct[m]<=2
            one[m]=int(ct[m]>=1); two[m]=int(ct[m]>=2)
    for bit in (1<<i for i in range(13)):
        for m in range(8192):
            if m&bit:
                one[m]|=one[m^bit];two[m]|=two[m^bit]
    cand=sorted((m for m in range(8192) if not two[m]),key=lambda c:(-c.bit_count(),c))
    return cand,one

@lru_cache(maxsize=4096)
def existence(base,slots,target):
    cand,one=tables(base)
    required=target-sum(c.bit_count() for c in base)
    # Independent iterative enumeration of unordered multisets, including the diagonal.
    for i,a in enumerate(cand):
        if slots*a.bit_count()<required:break
        if slots==1:return True
        for j in range(i,len(cand)):
            b=cand[j];need=required-a.bit_count()-b.bit_count()
            if a.bit_count()+(slots-1)*b.bit_count()<required:break
            if one[a&b]:continue
            if slots==2:return True
            for k in range(j,len(cand)):
                c=cand[k]
                if c.bit_count()<need:break
                if not one[a&c] and not one[b&c] and (a&b&c).bit_count()<=2:return True
    return False

def replay_math(out,arm,r):
    kind,d=r["kind"],r["details"]; results=[]
    if kind=="finite-threshold":
        for c in d["cases"]:
            base=tuple(x for i,x in enumerate(d["parent_masks"],1) if i not in c["removed"])
            assert list(base)==c["base_masks"]
            feasible=existence(base,d["slots"],d["target"])
            assert feasible==c["found"]
            if feasible:
                mat=list(base)+c["attainer"];assert row_check(mat)["valid"] and sum(map(int.bit_count,mat))>=d["target"]
            results.append(dict(removed=c["removed"],found=feasible))
    elif kind=="two-extension":
        for c in d["cases"]:
            base=tuple(c["base_masks"]);opt=c["max_total"]
            assert row_check(list(base)+c["attainer"])["valid"]
            assert sum(map(int.bit_count,list(base)+c["attainer"]))==opt and not existence(base,2,opt+1)
            results.append(opt)
    elif kind=="single-extension" or kind=="baseline" and "enumeration" in d:
        c=d["enumeration"]; base=tuple(d["base_masks"]);masks,_=tables(base)
        assert [sum(m.bit_count()==k for m in masks) for k in range(14)]==c["histogram_by_new_column_weight"]
        assert sorted(sum(1<<(r-1) for r in col) for col in c["optimal_extensions"])==sorted(v for v in masks if v.bit_count()==c["max_new_column_weight"])
        results.append(c["max_resulting_weight"])
    elif kind in ("matrix","baseline"):
        assert row_check(d["matrix_masks"])["valid"]
        results.append(sum(map(int.bit_count,d["matrix_masks"])))
    elif kind=="lean":
        f=out/"conditions"/arm/d["source"];assert sha(f)==d["sha256"]
        with tempfile.TemporaryDirectory(prefix="") as t:
            w=Path(t)
            for n in ("Frontier","Seed"):shutil.copyfile(PUB/(n+".olean"),w/(n+".olean"))
            write(w/"setup.json",dict(name="Attempt",isModule=True,plugins=[],dynlibs=[],options={},importArts={n:[[n+".olean"],[]] for n in ("Frontier","Seed")}))
            check=verify(w,lean_binary(),f.read_text())
            assert all(audited(check,k) for k in d["declarations"]),check
            results.append(check)
    else:raise ValueError(kind)
    return results

def main():
    finished=read(OUT/"completion.json");frozen=read(OUT/"frozen.json");protocol=read(OUT/"protocol.json")
    assert sha(OUT/"protocol.json")==frozen["protocol_sha256"]
    assert all(sha(PUB/f)==h for f,h in protocol["public_sha256"].items())
    assert all(sha(ROOT/f)==h for f,h in read(OUT/"implementation.json").items())
    audit={}
    for arm,st in finished.items():
        folder=OUT/"conditions"/arm
        responses=[];req=[];wires=[]
        for f in folder.glob("*/trajectory.jsonl"):
            for line in f.read_text().splitlines():
                e=json.loads(line)
                if e["event"]=="response":responses.append(e)
                if e["event"]=="request": req.append(e)
                if e["event"]=="wire_end" and e["operation"]=="generation": wires.append(e)
        shared=frozen["common_cost"]
        assert len(req)==len(wires)==st["requests"]-shared["requests"]
        for field in ["input","output"]:assert sum(e[field] for e in responses)+shared[field]==st[field]
        assert st["cpu_s"]<=LIMITS["cpu_s"] and st["requests"]<=LIMITS["requests"] and st["lean"]<=LIMITS["lean"]
        records=[];coverage=set();t=time.monotonic()
        for f in sorted((folder/"certificates").glob("*.json")):
            r=read(f);replayed=replay_math(OUT,arm,r)
            records.append(dict(id=r["id"],kind=r["kind"],claim=r["claim"],sha256=sha(f),verified=replayed))
            d=r["details"]
            if r["kind"]=="finite-threshold" and d["parent_masks"]==MASKS and d["slots"]==3 and d["target"]<=141:
                coverage.update(tuple(sorted(c["removed"])) for c in d["cases"] if len(c["removed"])==2 and not c["found"])
        tool_calls=[json.loads(x) for x in (folder/"tools.jsonl").read_text().splitlines()]
        audit[arm]=dict(cost=st,public_plan_cost_included=shared,new_physical_requests=len(req),return_count=len(responses),
            above_requested_output=sum(e["output_above_requested"] for e in responses),above_reserved_output=sum(e["output_above_reserved"] for e in responses),
            total_overrun=sum(e["over_total"] for e in responses),tool_counts=dict(Counter(e["tool"] for e in tool_calls)),
            replay_seconds=time.monotonic()-t,distinct_covered_seed_pairs=len(coverage),total_seed_pairs=231,certificates=records)
    write(OUT/"audit.json",audit)
if __name__=="__main__":main()
