"""Read-only progress without opening private model prompts."""
from pathlib import Path
import json,sqlite3
from datetime import datetime,timezone
r=Path(__file__).resolve().parent
for n in ('A1','B1','C1','A2','B2','C2'):
    fields=[]
    for name in ('registration','arms/P','arms/L'):
        path=r/n/name/'state.sqlite'
        if not path.exists():continue
        db=sqlite3.connect(path.as_uri()+'?mode=ro',uri=True,timeout=1)
        row=db.execute('select data from snapshot').fetchone()
        if row:
            s=json.loads(row[0]);v=s['resources'];fields.append((name.split('/')[-1],v['input']+v['output'],v['requests'],v['lean'],s['stop'],len(s.get('notices51',[]))))
        db.close()
    if fields:print(n,fields)
