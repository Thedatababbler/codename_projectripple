"""Independent prefix rebuild in a fresh temp directory with no experiment or network requests."""
from s43_history import *
from s4.public_evidence import fetch
from s43_run import packet,next_recipient
from research_loop.tool_runner import catalog
from s4.exchange import observe

def main():
    baseline=read(RUN/"snapshot/state.json")
    with TemporaryDirectory() as t:
        w=Path(t)
        for k in PUBLIC:(w/k).symlink_to(OLD/k)
        folder,s,checks=replay("P",w,cut=302)
        changed=[];unexpected=[]
        def diff(a,b,path):
            if type(a) is not type(b):unexpected.append(path)
            elif isinstance(a,dict):
                if a.keys()!=b.keys():unexpected.append(path)
                for k in a.keys()&b.keys():diff(a[k],b[k],path+[k])
            elif isinstance(a,list):
                if len(a)!=len(b):unexpected.append(path)
                for i,(x,y) in enumerate(zip(a,b)):diff(x,y,path+[i])
            elif a!=b:
                dest=changed if len(path)==5 and path[0]=="branches" and path[2]=="literature" and path[-1]=="utc" else unexpected
                dest.append(path)
        diff(s,baseline,[]);assert not unexpected,unexpected
        old=OLD/"arms/P";history=s["branches"]["2"]["history"];historical={}
        for l in rows(old/"events.jsonl"):
            if l["seq"]>302:break
            d=l["detail"]
            if l["kind"]=="generation_result" and d["applied"]["actor"]=="2":
                actual=read(old/"requests"/(d["wire"]+".json"))["payload"];v=d["applied"];historical[l["seq"]]=dict(wire=d["wire"],thought=v["thought"],obstacle=v["obstacle"],actions=v["actions"],already_in_payload=TARGET in encode(actual) or s["facts"][TARGET]["statement"] in encode(actual))
        assert len(historical)==6 and not any(v["already_in_payload"] for v in historical.values())
        a=fetch(folder,s,"2",dict(id="f6d21682300cb178de19"))
        assert a["status"]=="not_visible"
        orig_2=read(old/"requests/703a3040e5bc4b749e19d774b68b1506.json")
        packets={}
        for label in ("pull","notice"):
            x=deepcopy(s);x["intervention"]=label
            if label=="notice":observe(x,"2",TARGET,"controlled_notice")
            schedule(x);j=next_recipient(x);prepare_study(x,j)
            msg,tool,body=packet(folder,x,j)
            qq=dict(model=x["model"],job=j["id"],system=msg,tool=tool.tool_def.parameters_json_schema,payload=body)
            p=RUN/"arms"/label;ev=rows(p/"events.jsonl");w=next(e["detail"]["wire"] for e in ev if e["kind"]=="wire_send")
            actual=read(p/"requests"/(w+".json"))
            assert digest(actual)==digest(qq)
            packets[label]=dict(wire=w,request_hash=digest(actual),same_system=msg==orig_2["system"])
        filechecks={str(p.relative_to(RUN/"snapshot")):sha(p) for p in (RUN/"snapshot").rglob("*") if p.is_file() and p.name!="state.json"}
        for k,h in filechecks.items():assert sha(folder/k)==h
        durable(RUN/"snapshot-replication.json",dict(rebuilt_after_event=302,replayed_preceding_wires=len(checks),matched_actual_first_packets=packets,
            differences_only_audit_clock=changed,working_file_hashes=filechecks,read_other_author_private_receipt=a,historic_P2=historical))
if __name__=="__main__":main()
