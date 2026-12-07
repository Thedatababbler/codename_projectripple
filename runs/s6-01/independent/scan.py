"""Compact read-only evidence index for reviewers, including the first private view."""
from pathlib import Path
import json,sqlite3,sys
from collections import Counter
r=Path(__file__).resolve().parents[1]
def scan(n,a,verb='facts'):
    p=r/n/'arms'/a
    if not (p/'state.sqlite').is_file():return
    con=sqlite3.connect((p/'state.sqlite').as_uri()+'?mode=ro',uri=True)
    s=json.loads(con.execute('select data from snapshot').fetchone()[0]);cost=s['common_cost']['input']+s['common_cost']['output']
    notices={m.get('wire'):m for m in s['notices51'] if m.get('wire')};files={}
    for seq,kind,text in con.execute("select seq,kind,data from events where kind in ('generation_result','tool_result','wire_send') order by seq"):
        v=json.loads(text);j=s['jobs'].get(v.get('job'),{});actor=j.get('actor')
        if kind=='generation_result':
            cost+=v['input']+v['output'];raw=v.get('applied') or {}
            if verb=='thoughts':print(seq,cost,actor,raw.get('thought'), '\n', raw.get('judgments'))
        if kind=='wire_send' and verb=='views':
            w=v['wire'];pk=json.loads((p/'requests'/(w+'.json')).read_text())['payload']
            for z in (*pk.get('research_messages',[]),*pk.get('newly_read',[])):
                if z.get('author')==actor:continue
                if (actor,z['id']) in files:continue
                files[actor,z['id']]=True
                print(seq,cost,actor,z['id'],z['kind'],(z.get('statement') or z.get('conclusion') or '')[:100])
        if kind!='tool_result':continue
        op=j['action']['name']
        if verb=='tools' and op not in ('python_search','lean_submit','fixed_completion','check_task_witness','verify_exact','joint_lean'):continue
        if verb=='facts' and not v.get('certificate'):continue
        if verb not in ('facts','tools'):continue
        rr=p/'receipts'/('result-'+j['id']+'.json')
        print(seq,cost,actor,op,v.get('certificate',''),str(rr.name),v['result'][:265])
    if verb=='facts':print('status',s['stop'],s['resources'])
if __name__=='__main__':
    for a in (sys.argv[2] if len(sys.argv)>2 else 'PL'):print(sys.argv[1],a);scan(sys.argv[1],a,sys.argv[3] if len(sys.argv)>3 else 'facts')
