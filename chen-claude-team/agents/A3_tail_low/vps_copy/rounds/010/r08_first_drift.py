"""Locate the first mask whose geometry and drift budgets may overlap."""
from pathlib import Path
from itertools import combinations
from math import prod
import sys,json
R=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(R/'009'))
from r08_scale_masks import load
import r08_drift_exact as drift
from r08_layers_audit import read
O=406*10**16//210*210
drift.N0=O
def input_model():
    p=load(read('r08-layer406.json'))
    files=['r08-lower402.json','r08-pairs402.json','r08-extra402.json']
    lo={}
    for file in files:
        for k,v in read(file).items():
            key=tuple(int(i) for i in k.split(',') if int(i))
            lo[key]=int(v)*4284//4285
    for path in [R/'009'/'r08-lower406.json',R/'010'/'r08-full406.json']:
        for k,v in json.loads(path.read_text()).items():
            key=tuple(int(i) for i in k.split(',') if int(i))
            lo[key]=max(lo.get(key,0),int(v))
    Q,s,P,base=p
    singles=[lo.get((q,),0) for q in Q]
    other=[(sum(1<<Q.index(q) for q in k),v) for k,v in lo.items() if len(k)>1]
    grow=[s[j]-sum(P[max(i,j)][min(i,j)] for i in range(len(Q)) if j!=i) for j in range(len(Q))]
    return Q,P,base,singles,other,grow,lo[()]
def run(D,threshold=0):
    Q,P,base,singles,other,grow,root=input_model()
    end=O+D
    rough_fee=drift.costs(D,True)
    by={}
    def visit(j,ind,d,bits,u,low):
        if (O//d+1)*d>end:return
        L=max([low]+[v for m,v in other if m&bits==m])
        net=L-(u+999999)//1000000-22479422533
        if net<=rough_fee+threshold:
            by[d]=(net,tuple(Q[i] for i in ind))
        for k in range(j,len(Q)):
            nd=d*Q[k]
            if nd>end:break
            visit(k+1,ind+(k,),nd,bits|1<<k,u+grow[k]+sum(P[k][t] for t in ind),max(low,singles[k]))
    visit(0,(),210,0,base,root)
    worst=sorted(((O//d+1)*d,d,m) for d,m in by.items())
    print('unrefined weak masks',len(worst),'earliest hits',worst[:5],flush=True)
    return worst
if __name__=='__main__':run(int(sys.argv[1])//210*210)

def exact_endpoint():
    edge=1390686036958050
    # 03/09 independent four-factor cap included in the stored root margin.
    low=42135096074829
    for d in [edge,edge+210]:
        print('delta, right, cost, root surplus',d,O+d,drift.costs(d,True),low-drift.costs(d,True))
    assert all((O+edge+210)%q for q in input_model()[0])
if __name__=='__main__':exact_endpoint()
