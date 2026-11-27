"""Retarget b of the same complete b-independent ordinary state arrays.
Each input must have been generated with return_state=True by the certified
r10/r01 enclose implementation. A fresh root capacity check is mandatory.
"""
import argparse,json
from decimal import Decimal as D,getcontext
from pathlib import Path
from r06_jointq import union_trees,UNIT

def profiles_for(S,E,a,files):
    profiles=[]
    for fn in files:
        obj=json.loads(Path(fn).read_text())
        for row in obj if isinstance(obj,list) else [obj]:
            assert tuple(D(row[k]) for k in ('S','E','a'))==(S,E,a)
            unit=int(row['unit']); step=D(row['step']); guard=D(row['guard'])
            assert unit>0 and step>0 and guard>0
            state=row['state'];assert all(isinstance(x,int) and x>=0 for x in state)
            profiles.append((step,[(w*UNIT+unit-1)//unit for w in state],guard))
    assert profiles
    return profiles

if __name__=='__main__':
    getcontext().prec=50
    ap=argparse.ArgumentParser();ap.add_argument('S',type=D);ap.add_argument('E',type=D)
    ap.add_argument('--a',default=D('.093'),type=D);ap.add_argument('--b',type=D,nargs='+',required=True)
    ap.add_argument('--files',nargs='+',required=True);args=ap.parse_args()
    assert args.S<=args.E and D('.09')<=args.a<min(args.b) and max(args.b)<=D(1)/3
    profiles=profiles_for(args.S,args.E,args.a,args.files)
    for b in args.b:
        print(args.S,args.E,'b',b,'Q<',union_trees(args.S,args.a,b,profiles)+D('1e-15'),flush=True)
