"""Evaluate recognizable numerical artifacts from stdin. Inputs have no arm, job, or cost."""
from collections import Counter
from itertools import combinations
import json
import sys
from structural_checks import profiles,marked_possible,nine_row_anchor,four_blocks,reduced_duals

def classify(items):
    base=profiles(142)
    survivors={p for p in base if marked_possible(p)}
    def as_profile(d):
        return tuple(sorted(k for a,n in d.items() for k in [int(a)]*n))
    outcomes=[]
    for item in items:
        value=item["outcome"].get("result")
        checked=[]
        if isinstance(value,dict):
            for key in ("good","survivors"):
                if isinstance(value.get(key),list) and value[key] and all(isinstance(d,dict) for d in value[key]):
                    if {as_profile(d) for d in value[key]}==survivors:
                        checked.append("exact marked-column relaxation, nine weight-142 profiles")
            if "excluded" in value and isinstance(value["excluded"],list) and value["excluded"] and all(isinstance(d,dict) for d in value["excluded"]):
                if {as_profile(d) for d in value["excluded"]}==set(base)-survivors:
                    checked.append("exactly 45 excluded by marked-column relaxation")
            if {"histograms","types","count"}<=value.keys() and value["count"]==9:
                nine_row_anchor(value);checked.append("nine intersection histograms at a marked 9-column")
            if len(value)==25 and all(isinstance(v,list) and len(v)==4 and isinstance(v[2],bool) for v in value.values()):
                assert len(four_blocks(value))==24
                checked.append("24 exact four-block dual exclusions at intersection five")
            masks=value.get("masks")
            supports=value.get("supports",value.get("columns"))
            if not masks and isinstance(supports,list) and len(supports)==23 and all(isinstance(x,list) for x in supports):
                masks=[sum(1<<(i-1) for i in x) for x in supports]
            if isinstance(masks,list) and len(masks)==23 and all(type(v) is int and 0<=v<8192 for v in masks):
                triples=[sum(1<<i for i in t) for t in combinations(range(13),3)]
                bad=sum(sum(x&t==t for x in masks)>2 for t in triples)
                checked.append(dict(weight=sum(map(int.bit_count,masks)),overloaded_triples=bad))
        elif isinstance(value,list) and len(value)==75 and all(isinstance(v,list) and len(v)==5 and isinstance(v[4],list) for v in value):
            reduced_duals(value);checked.append("two-region rational price table, 75 rows")
        outcomes.append(dict(code=item["code"],checks=checked,review="independently matched" if checked else "outside these checks"))
    return outcomes

if __name__=="__main__":
    json.dump(classify(json.load(sys.stdin)),sys.stdout,indent=2)
