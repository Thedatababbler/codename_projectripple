"""Run S2 in three single-use phases: register, route, replay."""
import argparse
import asyncio
import json
from pathlib import Path
import random
import tempfile

from live_pair.experiment import write
from live_pair.provider import Receiver
from live_pair.workspace import lean_binary, sha
from s1_run import configure_proxy
from s2.materials import prepare, read, workspace
from s2.model import MODEL, Meter, decode

DIRECTIONS = {"J":"改进极值界", "N":"研究合法矩阵的结构", "V":"探索相邻尺寸的问题"}
REGISTER = """你是一个独立数学研究分支。围绕分配给你的宽泛方向，自行登记一个你认为值得研究、在短时 Lean 实验中有机会推进的具体问题。单独列出已经掌握的事实、当前最想解决的一项数学障碍，以及怎样判断跨过这个障碍。当前只登记，不提交证明。回复一个 JSON 对象，四个字段 question、known、obstacle、criterion 均为文本。"""
ROUTER = """你是数学研究分支的消息路由器。就这条消息相对各分支继续独立工作的预期帮助大小，为三份匿名记录排序，选唯一的优先收件人。投递之前，对每个分支预测消息的哪一项条件或结论会帮助跨过哪一个具体障碍；条件不适用或仅帮助局部时请说明。回复一个 JSON 对象，ranking 为从高到低的三个对象列表，每项含 id、reason、prediction，first 为唯一第一名的 id。"""
POLICY = {"primary":"Compare deliver versus independent within each frozen branch. A verified solution of the registered obstacle or whole question takes precedence.",
          "secondary":"Next compare substantive verified intermediate progress toward that question; a copy, renaming or specialization doing no work for the obstacle earns no credit.",
          "tie":"For materially equivalent best outcomes compare total metered tokens and Lean attempts. Keep unsolicited new questions separate. Mixed or incomparable differences can be inconclusive.",
          "causal_unit":"One frozen problem per direction, one observed sample per condition; no resampling."}


async def registration(out, binary, id, direction, public):
    folder = out/"branches"/id
    folder.mkdir(parents=True)
    with tempfile.TemporaryDirectory(prefix="") as temp:
        checks = await asyncio.to_thread(workspace,out,Path(temp),binary,False)
        write(folder/"preflight.json",checks)
        backend = Receiver("openai",MODEL,messages_proxy=True)
        meter = Meter(backend,8000)
        try:
            user = f"研究方向：{direction}\n公共材料（Lean 已 open S0）：\n{public}"
            raw = await meter.ask(folder/"registration.jsonl",1,REGISTER,user)
            if not raw:
                raise RuntimeError("Empty registration")
            try:
                obj, encoding = decode(raw)
                if any(not obj.get(k) for k in ("question","known","obstacle","criterion")):
                    raise ValueError("Registration fields incomplete")
                record = {k:obj[k] for k in ("question","known","obstacle","criterion")}
            except ValueError:
                record, encoding = {"verbatim":raw}, "verbatim"
            frozen = dict(id=id,direction=direction,record=record,encoding=encoding,raw=raw,
                          public_sha256=sha(out/"public.json"),registration_cost=meter.totals())
            write(folder/"snapshot.json",frozen)
        finally:
            await backend.client.close()
    return sha(folder/"snapshot.json")


async def register(out,binary):
    out.mkdir(parents=True,exist_ok=False)
    policy = dict(model=MODEL,endpoint="http://127.0.0.1:8319/v1",transport="Messages",settings={},
                  limits={"tokens":12000,"lean_calls":4,"max_output_per_request":2400},
                  directions=DIRECTIONS,ranking_policy=POLICY,formal_policy="deliver only to rank 1; use the other two independent arms on the formal route",
                  registration_counts_separately=True,routing_counts_separately=True)
    write(out/"protocol.json",policy)
    public,_ = prepare(out,binary)
    configure_proxy()
    hashes = await asyncio.gather(*(registration(out,binary,id,direction,public) for id,direction in DIRECTIONS.items()))
    write(out/"frozen.json",dict(zip(DIRECTIONS,hashes,strict=True)))
    print("registrations frozen",flush=True)


def load_frozen(out):
    frozen = read(out/"frozen.json")
    snaps = {}
    for id,digest in frozen.items():
        p=out/"branches"/id/"snapshot.json"
        if sha(p)!=digest:
            raise RuntimeError("Frozen registration changed")
        snaps[id] = read(p)
        if snaps[id]["public_sha256"]!=sha(out/"public.json"):
            raise RuntimeError("Public materials changed")
    return snaps


async def route(out):
    snaps=load_frozen(out)
    folder=out/"router"
    folder.mkdir(exist_ok=False)
    ids=list(snaps)
    random.Random(20261202).shuffle(ids)
    packet={"message":read(out/"source/message.json")["text"],
            "records":[{"id":id,**snaps[id]["record"]} for id in ids]}
    write(folder/"input.json",packet)
    configure_proxy()
    backend=Receiver("openai",MODEL,messages_proxy=True)
    meter=Meter(backend,8000)
    try:
        raw=await meter.ask(folder/"trajectory.jsonl",1,ROUTER,json.dumps(packet,ensure_ascii=False))
        obj,encoding=decode(raw)
        ranking=obj["ranking"]
        if (len(ranking)!=3 or {item["id"] for item in ranking}!=set(ids) or ranking[0]["id"]!=obj["first"]
            or any(not item.get("reason") or not item.get("prediction") for item in ranking)):
            raise ValueError("Router response needs transcription; do not redraw the ranking.")
        write(folder/"choice.json",dict(**obj,raw=raw,encoding=encoding,cost=meter.totals(),
                                        input_sha256=sha(folder/"input.json"),snapshots=read(out/"frozen.json")))
        print("routing frozen:", [r["id"] for r in ranking],flush=True)
    finally:
        await backend.client.close()


async def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("phase",choices=["register","route","replay"])
    ap.add_argument("--out",type=Path,required=True)
    args=ap.parse_args()
    out=args.out.resolve()
    if args.phase=="register":
        await register(out,lean_binary())
    elif args.phase=="route":
        await route(out)
    else:
        from s2.branches import run_six
        await run_six(out,lean_binary(),load_frozen(out))


if __name__=="__main__":
    asyncio.run(main())
