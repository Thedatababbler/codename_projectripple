import json
from pathlib import Path
import shutil
from copy import deepcopy
import tempfile
from s3.model import ROOT,PUB,read
from s3.toolbox import Toolbox, worker
from live_pair.workspace import audited
from research_loop.store import durable
from s4.controller import state_for
from s4.public_evidence import fetch
from .actions import action
from .state import seed
from .joint import check,resolve,submit
from .index import search
from .library import HERE,isolated
from .public import OLD

def historical(run):
    st=read(OLD/"stages.json");selected={}
    for row in st:
        arm=row["arm"]
        if arm=="P":continue
        folder=OLD/"arms"/arm;s=read(folder/"state.json")
        ev=[json.loads(l) for l in (folder/"events.jsonl").read_text().splitlines()]
        if arm=="L":
            o=row["exposures"][0];attempts=[]
            for v in row["nonpublished"]:
                j=s["jobs"][v["job"]]
                if j["actor"]==o["recipient"]:
                    sub=read(folder/"receipts"/(j["id"]+".json"))["outcome"]["result"]["ripple"]
                    attempts.append(dict(action=j["id"],rule=sub["rule"],before=sub["before"],after=len(sub["after"]),outcome=v["reason"]))
            selected["L"]=dict(first=o["first_response"],judgment=o["judgment"],attempts=attempts)
        else:
            fid=row["links"][0]["source"];jobs=s["jobs"]
            candidates=[e for e in ev if e["kind"]=="tool_result" and e["detail"]["branch"]=="2" and e["detail"]["name"] in ("bank_search","certificate") and fid in e["detail"]["result"]]
            trace=[]
            for name in ("bank_search","certificate"):
                e=next(x for x in candidates if x["detail"]["name"]==name);j=jobs[e["detail"]["job"]];w=jobs[j["cause"]]["wire"]
                trace.append(dict(seq=e["seq"],utc=e["utc"],query=j["action"],excerpt=e["detail"]["result"],request=str(folder/"requests"/(w+".json")),model_response=str(folder/"wire"/(w+".json"))))
            selected["R"]=dict(trace=trace,route=row["all_events"][fid],reads=[{k:o[k] for k in ("fact","recipient","utc","channel","judgment")} for o in row["exposures"]],dependency=row["links"][0],certificate=str(folder/"artifacts/certificates"/(fid+".json")))
    durable(run/"s41-trace.json",selected)

def test(run):
    a={"model_requests":0}
    with tempfile.TemporaryDirectory() as td:
        r=Path(td)
        for f in ["public-evidence.json","public-records.json","library.json","papers.sqlite","declarations.sqlite"]:
            if f=="public-evidence.json":shutil.copy2(run/f,r/f)
            else:(r/f).symlink_to(run.resolve()/f)
        old=read(OLD/"common.json")["plans"];pub=read(run/"public-start.json")
        def fresh(arm):
            f=r/"arms"/arm;f.mkdir(parents=True);s=state_for(arm,old,pub);seed(f,s);return f,s
        f,s=fresh("L");other,t=fresh("P")
        op=lambda name,args,actor="1":action(f,s,dict(id="test-"+name,actor=actor),name,args)
        cond=dict(object="13x23",representation="column_profile",weight_relation="eq",weight=142,upper22=True,family="arbitrary")
        res=op("search_facts",dict(query="degree sequence",conditions=cond,strict=True))
        assert res["matches"] and all(v["conditions"]["representation"]=="column_profile" for v in res["matches"])
        different=op("search_facts",dict(query="degree sequence",conditions={**cond,"weight_relation":"ge"},strict=True));assert not different["matches"]
        weak=op("search_facts",dict(query="degree sequence",conditions={**cond,"upper22":False}))
        assert any(v["differences"] for v in weak["matches"])
        a["unknown_name"]=res;a["missing_assumption"]=weak;a["incorrect_quantifier_strict"]=different
        gap=op("register_gap",dict(known="binary matrix",missing="degree sequence",goal="test",query="完全二部图",conditions=cond))
        assert gap["literature"]["matches"]
        a["cross_terms"]=gap["literature"];a["intentional_miss"]=op("search_papers",dict(query="xylzzqpr"))
        assert not a["intentional_miss"]["matches"] and op("search_gaps",dict(query="degree sequence"))["matches"] and not search(other,t,"1",dict(query="degree sequence"),True)
        doc=op("read_paper",dict(id="2608.08154v1",locator="Theorem 1.2"))
        assert doc["status"]=="read";quote=doc["text"].split("Theorem 1.2",1)[-1][:100].strip()
        a["read_page"]={k:v for k,v in doc.items() if k!="text"}
        a["passage"]=op("assess_paper",dict(id=doc["id"],section=doc["section"],offset=doc["offset"],quote=quote,theorem="Theorem 1.2",object="13x22",assumptions=[dict(condition="22 columns",status="open",evidence="target has 23")],conclusion="neighbor bound"))
        assert a["passage"]["application"]=="open"
        assert not search(other,t,"1",dict(query=a["passage"]["id"]))
        a["mathlib"]=op("search_lean",dict(query="sum_append"))
        assert a["mathlib"]["declarations"]
        parents=["p-18ded473b85c","p-cc9cd4cd1de3"]
        args=dict(parents=parents,object=dict(shape=[13,23],weight_relation="eq",weight=142,valid=True,upper22=True),applicability={i:"same matrix and total weight" for i in parents},bridge="distinct_column_instances",target="finite projection check",increment="combination excludes further feature values",projection="number_of_degree",degree=5,excluded=[2,3,4,5])
        j=dict(id="joint-test",actor="1")
        catalogue=read(r/"public-evidence.json")
        marginal=submit(f,s,j,args)
        if marginal["status"]=="verified_redundant":
            a["broader_public_slice_suppressed"]=marginal
            reduced_catalogue=deepcopy(catalogue)
            for entry in reduced_catalogue.values():entry.get("details",{}).pop("constraint",None)
            durable(r/"public-evidence.json",reduced_catalogue)
            v=submit(f,s,j,args)
            durable(r/"public-evidence.json",catalogue)
        else:v=marginal
        assert v["status"]=="strict_pass",v
        cert=read(f/"artifacts/certificates/f-joint-test.json");durable(run/"acceptance/joint.json",cert)
        shutil.copyfile(f/"artifacts/lean/f-joint-test.lean",run/"acceptance/joint.lean");durable(run/"acceptance/lean-replay.json",read(f/"artifacts/lean/f-joint-test.json"))
        a["joint_held_out_evaluator_only"]=dict(parents=parents,projection=args["projection"],degree=5,excluded=args["excluded"],result=v)
        for tag,change in [("upper22",dict(object={**args["object"],"upper22":False})),("quantifier",dict(object={**args["object"],"weight_relation":"ge"})),("missing_bridge",dict(bridge="none")),("no_increment",dict(excluded=[]))]:
            try:check({**args,**change},{i:resolve(f,s,"1",i) for i in parents})
            except ValueError as e:a[tag]=str(e)
            else:raise AssertionError(tag)
        from research_loop.tool_runner import toolbox
        for ident,theorem,statement,proof in [
            ("f-left","TakeLeft","∀ (P Q : Prop), P ∧ Q → P","fun _ _ h => h.1"),
            ("f-right","TakeRight","∀ (P Q : Prop), P ∧ Q → Q","fun _ _ h => h.2")]:
            box=toolbox(f,s,"1");box.call_id=ident
            assert box.lean_submit(theorem,statement,proof)["status"]=="strict_pass"
            s["facts"][ident]={"kind":"lean","statement":statement};s["branches"]["1"]["known"].append(ident)
        args2=dict(use=["f-left","f-right"],object="a conjunction",applicability={"f-left":"first conjunct","f-right":"second conjunct"},
                   bridge="same proposition pair",increment="exchange the conjunction",name="CommutePair",statement="∀ (P Q : Prop), P ∧ Q → Q ∧ P",
                   proof="fun P Q h => ⟨TakeRight P Q h, TakeLeft P Q h⟩")
        valid=op("joint_lean",args2)
        assert valid["status"]=="strict_pass",valid
        invalid=op("joint_lean",{**args2,"name":"WithoutParents","proof":"fun _ _ h => ⟨h.2,h.1⟩"})
        assert invalid["status"]=="error" and not invalid["actually_used"],invalid
        a["generic_kernel_composition"]=dict(accepted=valid,unused_parent_rejected=invalid)
        try:resolve(other,t,"1","f-joint-test")
        except ValueError:pass
        else:raise AssertionError("cross arm visibility")
        py=worker(r,dict(op="python",seed=[],code="import socket\ntry: socket.socket();result='open'\nexcept OSError as err:result=err.errno"))
        assert py.get("result")==1,py
        probe=(HERE/"broker.py").read_text().split('if __name__')[0]+"""\nfilesystem_boundary()
try: open(sys.argv[0] if False else '/root/projects/ripple/pyproject.toml'); result='allowed'
except OSError as err: result=err.errno
print(json.dumps(dict(project_errno=result,uid=os.getuid(),env=list(os.environ))))
"""
        priv=isolated(probe,{},5);assert priv["project_errno"]==13 and priv["uid"]==65534
        from .broker import endpoint
        for action_spec in (dict(operation="source",id="http://127.0.0.1"),dict(operation="qa",site="localhost",query="math"),dict(operation="crossref",query="secret /root/data")):
            try:endpoint(action_spec)
            except ValueError:pass
            else:raise AssertionError(action_spec)
        a["isolation"]=dict(python_socket_errno=py["result"],broker=priv,private_artifact_unavailable=True,invalid_targets_rejected=True)
    durable(run/"acceptance/results.json",a)
