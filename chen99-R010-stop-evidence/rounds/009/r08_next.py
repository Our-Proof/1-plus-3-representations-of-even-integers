"""Combine a moving-window weighted upper with lower bounds of a fixed smaller support."""
from decimal import Decimal as D, localcontext
from fractions import Fraction
from pathlib import Path
from math import ceil
import json,sys
from r08_scale_masks import load
from r08_scale_cost import bounds,prime_list,SIEVE_LIMIT
ROOT=Path(__file__).parent

def cert(A,B,upper_file,lower_file,extra_file=None,domain=None):
    def read(n):return json.loads((ROOT/n).read_text())
    def mask(k):return tuple(int(q) for q in k.split(',') if int(q))
    with localcontext() as ctx:
        ctx.prec=60
        new=ceil(100*(D(B).ln()+D('1e-35')))
    # Choose old X=4.01e18-2. Since X<=N-2, the actual new taper is larger.
    # The fresh denominator rescales the old lower (every old table has K=42.84).
    lower={mask(k):int(x)*4284//new for name in ['r08-lower402.json','r08-pairs402.json'] for k,x in read(name).items()}
    if (ROOT/'r08-extra402.json').exists():
        for k,x in read('r08-extra402.json').items():
            m=mask(k);lower[m]=max(lower.get(m,0),int(x)*4284//new)
    if lower_file:
        for k,v in read(lower_file).items():
            m=mask(k);lower[m]=max(lower.get(m,0),int(v))
    if extra_file:
        for k,v in json.loads(Path(extra_file).read_text()).items():
            m=mask(k);lower[m]=max(lower.get(m,0),int(v))
    q,s,p,empty=load(read(upper_file))
    four=next(bounds(40000,[B],prime_list(SIEVE_LIMIT)))[3]
    singles=[lower.get((x,),0) for x in q]
    other=[(sum(1<<q.index(z) for z in k),v) for k,v in lower.items() if len(k)>1]
    growth=[s[j]-sum(p[max(j,k)][min(j,k)] for k in range(len(q)) if j!=k) for j in range(len(q))]
    a0,b0=domain if domain is not None else (A,B)
    count=fail=possible=0;first=None;worst=None;positive=None;classes={}
    def visit(at,ind,d,mask,ub,lb):
        nonlocal count,fail,possible,first,worst,positive
        hits=b0//d-(a0-1)//d
        if not hits:return
        count+=1
        L=max([lb]+[v for m,v in other if m&mask==m])
        net=L-(ub+999999)//1000000-four
        F=tuple(q[j] for j in ind)
        if worst is None or net<worst[0]:worst=(net,F)
        if net>0 and (positive is None or net<positive[0]):positive=(net,F)
        if net<=0:
            fail+=1;possible+=hits
            point=((a0-1)//d+1)*d
            if first is None or point<first[0]:first=(point,F)
            classes[F[:2]]=classes.get(F[:2],0)+1
        for j in range(at,len(q)):
            nd=d*q[j]
            if nd>b0:break
            add=growth[j]+sum(p[j][k] for k in ind)
            visit(j+1,ind+(j,),nd,mask|1<<j,ub+add,max(lb,singles[j]))
    visit(0,(),210,0,empty,lower[()])
    print('domain, masks, four, worst, open masks/aggregate hits/first possible, groups')
    print(a0,b0,count,four,worst,fail,possible,first,classes)
    print('least positive margin',positive)
    return worst,positive
if __name__=='__main__':cert(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],sys.argv[4] if len(sys.argv)>4 else None,sys.argv[5] if len(sys.argv)>5 else None)
