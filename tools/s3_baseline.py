"""Offline replay of the frozen Python and Lean public baseline."""
from collections import Counter
from html.parser import HTMLParser
from itertools import combinations
from math import comb
from pathlib import Path
import re
import json,shutil,subprocess,tempfile
import sys
from s3.model import OUT,PUB,KIT,read,write,sha
from live_pair.workspace import lean_binary,audited

class AppendixColumns(HTMLParser):
    def __init__(self):
        super().__init__()
        self.columns = []

    def handle_starttag(self, tag, attrs):
        if tag == "math":
            tex = dict(attrs).get("alttext", "")
            for index, support in re.findall(r"B_\{(\d+)\}=\\\{([\d,]+)\\\}", tex):
                self.columns.append((int(index), list(map(int, support.split(",")))))

def replay_appendix():
    source = PUB / "literature/appendix.html"
    parser = AppendixColumns()
    parser.feed(source.read_text())
    seed = read(PUB / "seed.json")["columns"]
    assert parser.columns == list(enumerate(seed, 1))
    triples = {t: sum(set(t).issubset(c) for c in seed) for t in combinations(range(1, 14), 3)}
    saturated = {t for t, n in triples.items() if n == 2}
    blocked = sum(any(t in saturated for t in combinations(s, 3)) for s in combinations(range(1, 14), 4))
    saved = read(PUB / "appendix-replay.json")
    assert blocked == saved["four_subsets_blocked"] == comb(13, 4)
    assert saved["multiplicities"] == {str(k): v for k, v in Counter(triples.values()).items()}
    assert len(triples) == saved["number_of_triples"] and sha(source) == saved["raw_sha256"]
    return dict(ordered_columns=len(seed), blocked_four_subsets=blocked, multiplicities=saved["multiplicities"])

def main():
    pkg=KIT/"check_matrix.py";logs=[]
    for mode,expected in [(["--check-only"],read(PUB/"seed-check.json")),([],read(KIT/"expected.json"))]:
        cmd=[sys.executable,str(pkg),*mode];r=subprocess.run(cmd,capture_output=True,text=True,timeout=15)
        assert r.returncode==0 and json.loads(r.stdout)==expected
        logs.append(dict(command=cmd,exit=r.returncode,result=json.loads(r.stdout)))
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp)
        for mod,thms in [("Frontier",["Frontier.deletionBound","Frontier.drop_six","Frontier.attain_iff_extend"]),
                         ("Seed",["Baseline.seedChecked","Baseline.lower140"])]:
            shutil.copyfile(PUB/(mod+".lean"),w/(mod+".lean"))
            cmd=[str(lean_binary()),"-DwarningAsError=true","-o",mod+".olean",mod+".lean"]
            r=subprocess.run(cmd,cwd=w,env={"LEAN_PATH":".","LANG":"C.UTF-8"},capture_output=True,text=True,timeout=60)
            assert all(audited(dict(exit=r.returncode,output=r.stdout),t) for t in thms),r.stdout
            logs.append(dict(command=cmd,exit=r.returncode,stdout=r.stdout,file_sha256=sha(w/(mod+".lean"))))
    profiles=[]
    for d in range(14):
        assert comb(d,3)-15*d+70>=0
    for n5 in range(2):
        for n8 in range(2):
            for n6 in range(24-n5-n8):
                ds=[5]*n5+[6]*n6+[7]*(23-n5-n6-n8)+[8]*n8
                if sum(ds)==145 and sum(comb(v,3) for v in ds)<=572:profiles.append({str(k):v for k,v in Counter(ds).items()})
    def sortkey(x):return tuple(sorted(x.items()))
    assert sorted(profiles,key=sortkey)==sorted([z["profile"] for z in read(PUB/"literature/z13_23_upper_144.json")["upper_bound"]["cases"]],key=sortkey)
    write(OUT/"baseline-audit.json",dict(checks=logs,appendix=replay_appendix(),proof_of_scope="At 145 ones penalty budget is 7; d outside [5,8] has penalty >7, each of degrees 5 and 8 costs >=5; compare all remaining profiles.",dfield_profiles=profiles))
if __name__=="__main__":main()
