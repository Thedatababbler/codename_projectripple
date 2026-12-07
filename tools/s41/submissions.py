"""Research-facing protocol, trusted subprocess verification, and replay of a stored receipt."""
import json
from pathlib import Path
import resource
import subprocess
import sys
from research_loop.store import durable,digest
from s3.model import read,sha

GUIDE="""普通 result 保留为探索。若试算产生候选排除，可令 result={'ripple':submission}，系统自动独立核验、发表。字段 rule,weight,premises,before,after。profile_capacity/profile_marked/profile_rowpair 的 premises=['Upper22']，分别按全局三元组容量、标记最大列四类容量、行对容量筛查；before 是 'domain'、'capacity' 或已知的同域证书 ID。after 是完整存活列型列表，每型用 23 个列重或 {列重:数量}。pair_dual 另给 overlap=s、prices=[[p,q,terms],…]，p≤q 是两列在交集外的大小；before='domain' 或已知同域证书，after 为全部未排除的 [p,q]。terms=[[类别,整数或分数字符串],…]；类别 'count'、三元组在交集与补集内的 [i,3-i]，或在交集、仅第一列、仅第二列、其余区域中的四元数组。premises=[] 或 ['Upper22']。完整范围与命题由检查器生成。需要打包谱格式或精确规则可用 result_schema。"""
SCHEMA=dict(profile="13×23, E=140..143; min degree E−137 under Upper22. Domain = ALL nondecreasing 23 weights summing to E. capacity keeps ΣC(d,3)≤572. marked keeps exactly those with feasible remaining four triple-class capacities at a maximum column. rowpair checks Σd·C(d,2) ≤ 78·max Σd for a submultiset with Σ(d−2)≤22.",
            pair="13×23, exact E, two anchors intersect in s; all 0≤p≤q and p+q≤13−s. Supply a price row for each excluded case. Each other allowable column must cost ≥ its weight and both anchors plus total dual budget must be <E. Include ALL other cases in after.",
            packing="Optional finite model only: {rule:'packing', scope:{points,size,blocks,max_intersection,missing_size,offset,penalty},premises:[],before:'domain',after:[sorted score vectors]}. Unordered distinct k-blocks pairwise overlap at most max_intersection. A distinguished missing subset is contained in no block. Score offset−penalty·degree−membership in missing subset. Bounded exact search.",
            prerequisites="A prior certificate ID in before is a checked evidence dependency. All published scopes carry explicit assumptions; other research claims require their own verification.")
def bounded(sub,parent=None):
    def limit():
        resource.setrlimit(resource.RLIMIT_CPU,(10,11));resource.setrlimit(resource.RLIMIT_AS,(512<<20,512<<20))
    try:
        r=subprocess.run([sys.executable,"-I","-B",str(Path(__file__).with_name("checker.py"))],
            input=json.dumps(dict(submission=sub,parent=parent)),capture_output=True,text=True,preexec_fn=limit,timeout=14)
        if r.returncode:return dict(status="exploratory",reason="checker interrupted",exit=r.returncode)
        return json.loads(r.stdout)
    except (subprocess.TimeoutExpired,ValueError) as e:return dict(status="exploratory",reason=str(e)[:200])

def process(folder,s,j,outcome):
    data=outcome.get("result")
    if outcome.get("status")!="ok" or not isinstance(data,dict) or "ripple" not in data:return outcome
    sub=data["ripple"]; actor=j["actor"]; parent=None
    before=sub.get("before") if isinstance(sub,dict) else None
    checked=None
    def file(fid):return folder/"artifacts/certificates"/(fid+".json")
    if isinstance(before,str) and before not in {"domain","capacity"}:
        if before in s["branches"][actor]["known"] and before in s["facts"] and s["facts"][before]["kind"]=="structured":
            p=read(file(before));parent=dict(id=before,**p["details"]["verified"])
        else:checked=dict(status="exploratory",reason="predecessor absent from visible verified same-arm facts")
    if "matrix_masks" in data:
        checked=dict(status="exploratory",reason="submit one evidence kind per result; existing witness checking is retained")
    if not checked:checked=bounded(sub,parent)
    if checked["status"]=="verified":
        cert=checked["certificate"];k=digest(cert["scope"]);existing=s.setdefault("structured_sets",{}).get(k)
        keep=set(map(tuple,cert["after"]))
        old=set(map(tuple,existing)) if existing is not None else None
        is_known=cert["scope"].get("weight")==143 and "Upper22" in cert["scope"]["premises"] and "prior142" in s["public"]
        if is_known or (old is not None and old<=keep):
            checked=dict(status="verified_redundant",reason="no further reduction in this scope",identity=cert["identity"])
        else:
            s["structured_sets"][k]=sorted(keep if old is None else old&keep)
            fid="f-"+j["id"]
            details=dict(submission=sub,verified=cert,parent=before if parent else None,raw_sha256=sha(folder/"receipts"/(j["id"]+".json")),
                         incremental_removed=cert["removed"] if old is None else len(old-keep))
            durable(file(fid),dict(id=fid,author=actor,kind="structured",claim=cert["statement"],details=details))
            checked=dict(status="verified",identity=cert["identity"],present=fid,removed=details["incremental_removed"])
    durable(folder/"validation"/(j["id"]+".json"),checked)
    return dict(status=outcome["status"],validation=checked,raw_receipt=j["id"])

def replay(folder,record):
    details=record["details"];pre=details["parent"]
    parent=None
    if pre:parent=dict(id=pre,**read(folder/"artifacts/certificates"/(pre+".json"))["details"]["verified"])
    raw=folder/"receipts"/(record["id"][2:]+".json")
    assert sha(raw)==details["raw_sha256"] and read(raw)["outcome"]["result"]["ripple"]==details["submission"]
    checked=bounded(details["submission"],parent)
    assert checked["status"]=="verified" and checked["certificate"]==details["verified"]
    return [dict(independent=True,identity=checked["certificate"]["identity"],parent=pre,scope=checked["certificate"]["scope"])]
