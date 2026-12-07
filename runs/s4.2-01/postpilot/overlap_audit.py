"""Offline only. Compare both original L outputs with independent filtering of the earlier larger domain."""
from collections import Counter
from pathlib import Path
from itertools import combinations
from math import comb
from s3.model import read,sha
from research_loop.store import durable
from s42.joint import compile_source
from live_pair.workspace import audited

run=Path(__file__).resolve().parents[1]
folder=run/"arms/L"
raw_ids=["510758d26377fffd5ac8","019d0e8645e455400986"]
provenance=read(run/"provenance-private.json")
prior_file=Path(provenance["p-922d47578e85"][0]["path"])
old=read(prior_file)["outcome"]["result"]
def norm(data):
    return tuple(sorted((d,x,n) for d,x,n in data if n))
initial={norm((t[0]+t[1],t[0],n) for t,n in zip(old["types"],h)) for h in old["histograms"]}
sources=[folder/"receipts"/(j+".json") for j in raw_ids]
first=read(sources[0])["outcome"]["result"];second=read(sources[1])["outcome"]["result"]
A={norm((d,x,n) for (d,x),n in rows) for rows,loads in first}
B={norm((d,x,n) for d,x,y,n in rows) for rows,slack in second}
profile=read(run/"public-evidence.json")["p-18ded473b85c"]["details"]["verified"]
allowed_profiles={tuple(p) for p in profile["after"] if max(p)==9}
def degrees(row):return tuple(sorted([9]+[d for d,x,n in row for _ in range(n)]))
cap=[2*comb(9,k)*comb(4,3-k)-(comb(9,3) if k==3 else 0) for k in range(4)]
def consumption(row):return [sum(n*comb(x,k)*comb(d-x,3-k) for d,x,n in row) for k in range(4)]
for rows,loads in first:
    assert consumption(norm((d,x,n) for (d,x),n in rows))==loads
for rows,slack in second:
    assert all(d==x+y for d,x,y,n in rows)
    assert [c-v for c,v in zip(cap,consumption(norm((d,x,n) for d,x,y,n in rows)))]==slack
expected={h for h in initial if degrees(h) in allowed_profiles and all(x<=4 for d,x,n in h)}
assert A==B==expected and (len(initial),len(A))==(9,7)
excluded=[dict(histogram=h,violates_minimum_column_weight=any(d<5 for d,x,n in h),violates_nine_anchor_overlap_limit=any(x>4 for d,x,n in h)) for h in sorted(initial-A)]
assert all(v["violates_minimum_column_weight"]!=v["violates_nine_anchor_overlap_limit"] for v in excluded)
def lean(hs):return "["+",".join("["+",".join(f"({d},{x},{n})" for d,x,n in h)+"]" for h in sorted(hs))+"]"
source=f"""module
public import Std
public abbrev Hist := List (Nat × Nat × Nat)
@[expose] public def oldHist : List Hist := {lean(initial)}
@[expose] public def survivors : List Hist := {lean(A)}
@[expose] public def fits (h : Hist) : Bool := h.all (fun (d,x,_) => 5 ≤ d && x ≤ 4)
public theorem replayFinite : oldHist.filter fits = survivors := by decide
public theorem survivorCount : survivors.length = 7 := by decide
#print axioms replayFinite
#print axioms survivorCount
"""
path=run/"postpilot/Seven.lean";path.write_text(source);out=compile_source(source)
assert all(audited(out,n) for n in ("replayFinite","survivorCount")),out
events=[e for e in map(__import__("json").loads,(folder/"events.jsonl").read_text().splitlines()) if e["kind"]=="tool_result" and e["detail"]["job"] in raw_ids]
durable(run/"postpilot/seven.json",dict(old_source=str(prior_file),old_digest=sha(prior_file),source_files=[str(p) for p in sources],source_digests=[sha(p) for p in sources],
  scope="Upper22, valid 13x23, weight 142, a specified weight-nine column",capacities=cap,old=9,surviving=7,
  counts_by_profile={str(sorted(Counter(p).items())):sum(degrees(h)==p for h in A) for p in allowed_profiles},
  two_exclusions=excluded,lean_sha=sha(path),offline_kernel=out,events=[dict(utc=e["utc"],resources=e["detail"]["resources"]) for e in events],
  online_publications=0,remaining_obligations="matrix-to-histogram and overlap bound remain externally verified premises; no claim that a survivor is realizable"))
print([(e["utc"],e["detail"]["resources"]["input"]+e["detail"]["resources"]["output"]) for e in events],out)
