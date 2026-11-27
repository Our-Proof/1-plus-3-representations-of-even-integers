"""Read-only check of live seat metadata and last per-turn model context for both teams."""
import json
import sqlite3
from datetime import datetime, timezone
from pathlib import Path

BASE = Path.home()/'.codex'
ROOTS = {'VPS64': '01a211ce-3b33-71f2-971d-6319c2bf00a5',
         'VPS99': '01a21762-ddd1-76f1-8d5c-1b9b43da1afd'}


def db(name):
    return sqlite3.connect((BASE/name).as_uri()+'?mode=ro',uri=True)


def runtime(path):
    pending=b''
    with Path(path).open('rb') as fh:
        fh.seek(0,2)
        position=fh.tell()
        while position:
            width=min(position,131072)
            position-=width
            fh.seek(position)
            slab=fh.read(width)+pending
            rows=slab.split(b'\n')
            pending=rows.pop(0) if position else b''
            for row in reversed(rows):
                if b'"turn_context"' not in row[:160]:continue
                record=json.loads(row)
                if record['type']=='turn_context':
                    p=record['payload']
                    return {'model':p.get('model'),'effort':p.get('effort'),'at':record['timestamp']}
    return None


def check():
    data={'utc':datetime.now(timezone.utc).isoformat(),'teams':{}}
    with db('state_5.sqlite') as state, db('goals_1.sqlite') as goals:
        goal_table=next(n for n, in goals.execute("select name from sqlite_master where type='table'")
                        if {'thread_id','status','objective'}<={r[1] for r in goals.execute('pragma table_info('+n+')')})
        for label,root in ROOTS.items():
            seats=[]; archived=[]; seen=set(); pending=[(root,0)]
            while pending:
                ident,depth=pending.pop()
                if ident in seen:continue
                seen.add(ident)
                row=state.execute('select agent_path,model,reasoning_effort,rollout_path,archived from threads where id=?',(ident,)).fetchone()
                path,model,effort,log,is_archived=row
                pending.extend((cid,depth+1) for cid, in state.execute(
                    'select child_thread_id from thread_spawn_edges where parent_thread_id=? union select id from threads where attached_thread_parent_id=?',(ident,ident)))
                if is_archived:
                    archived.append({'id':ident,'role':path,'model':model,'effort':effort})
                    continue
                actual=runtime(log)
                if actual is None or (actual['model'],actual['effort'])!=(model,effort):
                    raise ValueError(('runtime/config mismatch',label,ident,model,effort,actual))
                if depth and (model,effort)!=('gpt-6.2-sol','high'):
                    raise ValueError(('live child mismatch',label,ident,model,effort))
                seats.append({'id':ident,'role':path or label,'depth':depth,'runtime':actual})
            status=goals.execute('select status from '+goal_table+' where thread_id=?',(root,)).fetchone()[0]
            assert status=='active'
            data['teams'][label]={'goal':status,'seats':sorted(seats,key=lambda r:r['role']),'archived':archived}
    return data


if __name__=='__main__':
    print(json.dumps(check(),ensure_ascii=False,indent=2))
