import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from pydantic_ai import Tool
from live_pair.workspace import lean_binary, audited
from s1.materials import verify
from s1.session import command
from s3.model import ROOT, OUT, PUB, KIT, LIMITS, sha, read, write, brief
from s3.certificates import labels, row_check
sys.path.insert(0,str(KIT))
import check_matrix as kit

MASKS=kit.column_masks(read(PUB/"seed.json")["columns"])
LIB=read(PUB/"literature.json")
LEAN=lean_binary()
HEADER="module\npublic meta import Lean\npublic import Frontier\npublic import Seed\nopen Frontier Baseline\n"+(ROOT/"tools/s1/Commands.lean").read_text()+"\n"
def sig(ms):
    return (sorted(c.bit_count() for c in ms),sorted(sum((c>>i)&1 for c in ms) for i in range(13)))
def simple_shape(masks):
    if len(masks)>30 or any(type(c) is not int or not 0<=c<8192 for c in masks):
        raise ValueError("Require up to 30 masks in [0,8191]")
def worker(work,data):
    output=work/"output.tmp"
    # One bounded file for stdout/stderr, no pipe buffering of untrusted output.
    with output.open("wb") as f:
        try:
            r=subprocess.run(["/usr/bin/python3","-I","-S",str(ROOT/"tools/s3/worker.py")],cwd=work,
                env={"LANG":"C.UTF-8"},input=json.dumps(data).encode(),stdout=f,stderr=subprocess.STDOUT,timeout=14)
        except subprocess.TimeoutExpired:
            return {"status":"unknown","reason":"14 second wall limit","exit":"timeout"}
    raw=output.read_bytes().decode(errors="replace")
    if r.returncode:return dict(status="unknown" if r.returncode<0 else "error",exit=r.returncode,diagnostic=brief(raw,1600))
    try:value=json.loads(raw)
    except ValueError:return dict(status="error",exit=0,diagnostic=brief(raw,1600))
    return dict(status="ok",exit=0,result=value)

class Toolbox:
    def __init__(self, folder, state, brain, author):
        self.folder=folder;self.state=state;self.brain=brain;self.author=author
        self.certs=folder/"certificates";self.certs.mkdir(exist_ok=True)
        self.tools=[Tool(m) for m in [self.check_witness,self.enumerate_extensions,self.pair_completion,self.completion_search,
            self.python_search,self.literature_lookup,self.lean_lookup,self.lean_submit,self.bank_search,self.publish]]
        self.schemas={t.name:t for t in self.tools}
        self.call_id=""
    def certify(self,kind,claim,details,share):
        cid=self.call_id
        record=dict(id=cid,author=self.author,kind=kind,claim=claim,details=details)
        write(self.certs/(cid+".json"),record)
        self.brain["seen"].append(cid)
        if share:self.publish(cid)
        return dict(id=cid,kind=kind,claim=claim,published=cid in self.state["bank"])
    def publish(self,certificate:str)->dict:
        """Publish an existing independently checked certificate from your own workspace to this condition's shared bank."""
        if certificate not in self.brain["seen"]:return dict(status="missing")
        record=read(self.certs/(certificate+".json"))
        if record["kind"]=="baseline":return dict(status="duplicate public baseline")
        if certificate not in self.state["bank"]:self.state["bank"].append(certificate)
        return dict(status="published",id=certificate)
    def check_witness(self,columns:list[list[int]],share:bool=True)->dict:
        """Kit check_witness. Supply one-based row supports in column order. Also verifies via all row triples."""
        masks=kit.column_masks(columns);simple_shape(masks)
        result=kit.check_witness(columns); other=row_check(masks)
        assert result["valid"]==other["valid"]
        if not result["valid"]:return result
        useful=len(masks)==23 and result["weight"]>140 or len(masks)==22 and result["weight"]>=137 and sig(masks)!=sig(MASKS)
        claim=f'{len(masks)} columns on 13 rows, valid explicit matrix, weight {result["weight"]}'
        cert=self.certify("matrix" if useful else "baseline",claim,{"matrix_masks":masks,"kit":result,"independent":other},share)
        return {**result,**cert}
    def enumerate_extensions(self,columns:list[list[int]],share:bool=True)->dict:
        """Kit enumerate_extensions. Exhaust all 8192 new columns on a specified fixed base, independently cross-checked."""
        masks=kit.column_masks(columns);simple_shape(masks)
        result=kit.enumerate_extensions(columns)
        best=result["optimal_extensions"][0]
        assert row_check(masks+kit.column_masks([best]))["valid"]
        known=sig(masks)==sig(MASKS)
        claim=f'On the specified fixed {len(masks)}-column base (weight {result["seed"]["weight"]}), exhaustive maximum added column weight {result["max_new_column_weight"]}; attainable total {result["max_resulting_weight"]}.'
        cert=self.certify("baseline" if known else "single-extension",claim,{"base_masks":masks,"enumeration":result},share)
        return {**cert,"one_optimum":best,"histogram":result["histogram_by_new_column_weight"]}
    def pair_completion(self,remove_each:list[int],base_masks:list[int]|None=None,share:bool=True)->dict:
        """On the given base (default Appendix matrix), remove each specified 1-based column independently and optimize TWO new columns exhaustively. Empty list means optimize two appended columns on the base unchanged. Report precisely scoped certificate, or unknown on timeout."""
        base=MASKS if base_masks is None else base_masks
        simple_shape(base)
        if len(base)>23 or len(set(remove_each))!=len(remove_each) or any(i<1 or i>len(base) for i in remove_each):raise ValueError("Invalid removal indices")
        with tempfile.TemporaryDirectory(prefix="") as tmp:
            result=worker(Path(tmp),dict(op="pair_family",base=base,remove_each=remove_each))
        if result["status"]!="ok":return result
        rows=result["result"]
        vals=[r["max_total"] for r in rows]
        claim=f'Fixed base weight {sum(c.bit_count() for c in base)} / {len(base)} columns; independently delete one index in {remove_each} (none if empty), then append two arbitrary columns. Across exactly these {len(rows)} cases maximum total {max(vals)}. Per-case optima {vals}.'
        for row in rows:
            masks=row["base_masks"]+row["attainer"]
            assert row_check(masks)["valid"] and sum(c.bit_count() for c in masks)==row["max_total"]
        cert=self.certify("two-extension",claim,{"parent_masks":base,"remove_each":remove_each,"cases":rows},share)
        return {**cert,"best_attainer_masks":rows[vals.index(max(vals))]["attainer"]}
    def completion_search(self,remove_sets:list[list[int]],slots:int,target:int,base_masks:list[int]|None=None,share:bool=True)->dict:
        """Finite threshold search: independently delete each given set of 1-based column indices from the supplied base (default seed); append slots=1,2,3 freely chosen columns to reach target total. Two exact encodings cross-check each completed case. Unfinished cases are unknown. [[]] keeps the base intact."""
        base=MASKS if base_masks is None else base_masks
        simple_shape(base)
        if not 1<=slots<=3 or not 0<=target<=299 or not 1<=len(remove_sets)<=300 or any(len(set(s))!=len(s) or any(i<1 or i>len(base) for i in s) for s in remove_sets):raise ValueError("invalid cases")
        with tempfile.TemporaryDirectory(prefix="") as tmp:
            r=worker(Path(tmp),dict(op="threshold",base=base,slots=slots,target=target,remove_sets=remove_sets))
        if r["status"]!="ok":return r
        data=r["result"];cases=data["cases"]
        if not cases:return dict(status="unknown",reason="no finished case",unfinished=len(data["unresolved"]))
        pos=[x for x in cases if x["found"]];neg=[x["removed"] for x in cases if not x["found"]]
        claim=f'On this fixed base ({len(base)} columns, weight {sum(map(int.bit_count,base))}), delete the specified sets individually and append {slots} columns; target total {target}. Certified negative cases {len(neg)} (indices {brief(neg,520)}), certified positive cases {len(pos)}, unfinished {len(data["unresolved"])}. Exact lists recorded by ID.'
        kind="baseline" if all(x["removed"]==[] for x in cases) and slots==1 and sig(base)==sig(MASKS) else "finite-threshold"
        cert=self.certify(kind,claim,dict(parent_masks=base,slots=slots,target=target,**data),share)
        return {**cert,"first_solution":(pos[0]["base_masks"]+pos[0]["attainer"] if pos else None),
                "last_completed":cases[-1]["removed"],"next_unresolved":data["unresolved"][:1]}
    def python_search(self,code:str)->dict:
        """Run stdlib Python on isolated 10-CPU-second worker. seed=list of Appendix column masks; itertools, math, random, collections, functools, time, labels, check_witness, enumerate_extensions available. Assign JSON-serializable result. Return result={'matrix_masks':[...]} for independent automatic witness checking. Other exploratory output has no certification."""
        with tempfile.TemporaryDirectory(prefix="") as tmp: r=worker(Path(tmp),dict(op="python",seed=MASKS,code=code))
        data=r.get("result")
        if isinstance(data,dict) and "matrix_masks" in data:
            simple_shape(data["matrix_masks"])
            r["checked"]=self.check_witness([labels(c) for c in data["matrix_masks"]])
        return r
    def literature_lookup(self,query:str)->dict:
        """Find original-source positions in the prechecked, frozen public literature index within 2 seconds; missing is explicit. Empty query lists all."""
        tokens=re.findall(r'[\w×]+',query.lower())
        words=[(sum(q in json.dumps(r,ensure_ascii=False).lower() for q in tokens),r) for r in LIB]
        matches=[v for score,v in sorted(words,key=lambda z:-z[0]) if score or not tokens]
        return dict(status="located" if matches else "missing",source="frozen author-source index",seconds_limit=2,records=matches[:4])
    def lean_lookup(self,query:str)->dict:
        """Search public local Lean definitions/theorems and your known certificates. Empty query returns public declarations."""
        lines=[]
        for f in [PUB/"Frontier.lean", PUB/"Seed.lean"]:
            for i,line in enumerate(f.read_text().splitlines(),1):
                if (("public " in line and any(k in line for k in ("theorem","def ","abbrev"))) and query.lower() in line.lower()):
                    lines.append(f"{f.name}:{i} {line}")
        for cid in self.brain["seen"]:
            r=read(self.certs/(cid+".json"))
            if r["kind"]=="lean" and query.lower() in r["claim"].lower():lines.append(cid+" "+r["claim"])
        return dict(status="located" if lines else "missing",matches=lines[:24])
    def bank_search(self,query:str="")->dict:
        """Pull verified facts from your condition's shared bank. Empty query lists all. The returned IDs may be used in lean_submit; exact finite data available by querying its ID."""
        matches=[]
        for cid in self.state["bank"]:
            r=read(self.certs/(cid+".json"))
            if query and query.lower() not in (cid+" "+r["claim"]).lower():continue
            if cid not in self.brain["seen"]:self.brain["seen"].append(cid)
            item={k:r[k] for k in ("id","author","kind","claim")}
            if query==cid:item["details"]=r["details"]
            matches.append(item)
        return dict(status="ok",facts=matches)
    def lean_submit(self,name:str,statement:str,proof:str,use:list[str]|None=None,share:bool=True)->dict:
        """Strictly kernel-check a theorem term. open Frontier Baseline, Lean core/Std (no mathlib tactics). Matrix=List Nat; pop, weight, Valid, covers, triples, seed. use=[certificate IDs] includes earlier visible Lean statements/proofs. Successful proofs may be published."""
        if self.state["lean"]>=LIMITS["lean"]:return dict(status="lean_budget")
        if not re.fullmatch("[A-Za-z][A-Za-z0-9_]{0,65}",name):raise ValueError("simple identifier required")
        use=list(dict.fromkeys(use or [])); ordered={}
        for cid in use:
            if cid not in self.brain["seen"]:raise ValueError("retrieve certificate before use")
            r=read(self.certs/(cid+".json"))
            if r["kind"]!="lean":raise ValueError("Only Lean certificates can be imported")
            ordered.update(r["details"]["declarations"])
        if name in ordered:raise ValueError("duplicate declaration")
        ordered[name]=command("checked_prop",name,statement,proof)
        src=HEADER+"".join(ordered.values())+"".join(f"#print axioms {n}\n" for n in ordered)
        if use:src+="".join(f"trace_use {name} {n}\n" for n in ordered if n!=name)
        f=self.folder/"lean"/(self.call_id+".lean");f.parent.mkdir(exist_ok=True);f.write_text(src)
        self.state["lean"]+=1
        with tempfile.TemporaryDirectory(prefix="") as tmp:
            w=Path(tmp)
            for mod in ("Frontier","Seed"):shutil.copyfile(PUB/(mod+".olean"),w/(mod+".olean"))
            write(w/"setup.json",dict(name="Attempt",isModule=True,plugins=[],dynlibs=[],options={},importArts={m:[[m+".olean"],[]] for m in ("Frontier","Seed")}))
            result=verify(w,LEAN,src)
        write(f.with_suffix(".json"),result)
        if not all(audited(result,n) for n in ordered):
            return dict(status="unknown" if result['exit']=="timeout" or isinstance(result["exit"],int) and result["exit"]<0 else "failed",exit=result["exit"],diagnostic=brief(result["output"],1800))
        cert=self.certify("lean",name+" : "+statement,dict(declarations=ordered,source=str(f.relative_to(self.folder)),sha256=sha(f),stdout=result["output"]),share)
        return {**cert,"status":"strict_pass","axioms":result["output"]}
