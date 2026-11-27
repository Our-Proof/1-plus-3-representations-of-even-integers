"""Check the 4.02e18 translated masks without the lead's recursive cap updates."""
from decimal import Decimal as E, localcontext
from itertools import combinations
from math import prod,isqrt,ceil,gcd
from pathlib import Path
import json
root=Path(__file__).parent
def read(name):return json.loads((root/name).read_text())
def fee(d,x):
    with localcontext() as ctx:
        ctx.prec=75
        v=E(d);y=E(x);l=v.ln();u=y.ln();t=(2*v).ln();s=E(2).ln();c=E('1.1')
        upper=v*l/(l-c)+isqrt(d)+1+4*v*s/l
        upper+=v*y/((y-v)*(u-c))+v*(((u-c)/(t-c)).ln()+s/(t-c))
        return ceil(max(upper/42,(v+1)/((v+1).ln()-c))+E('1e-40'))
def main():
    tab=read('r08-layer402.json');q=tab['qs'];n=len(q)
    s=list(map(int,tab['single']));pairs=[[int(v) for v in r] for r in tab['pair']]
    assert int(tab['gross'])-sum(s)+sum(map(sum,pairs))==int(tab['empty'])
    lower={tuple(map(int,k.split(','))):int(v) for f in ['r08-lower402.json','r08-pairs402.json'] for k,v in read(f).items()}
    base=lower.pop((0,)); zeros=read('lead_402_sparse.json')
    origin=402*10**16//210*210;D=zeros['span'];end=origin+D
    budget=fee(D,origin-2);bad=set();seen=weak=0;minimum=None
    for k in range(n+1):
        if 210*prod(q[:k])>end:break
        for F in combinations(range(n),k):
            d=210*prod(q[i] for i in F)
            first=(origin//d+1)*d
            if first>end:continue
            seen+=1
            G=tuple(j for j in range(n) if j not in F)
            # Direct complement evaluation: retain the singleton savings and
            # the intersections for q,r that do not divide the real target.
            cap=int(tab['gross'])-sum(s[j] for j in G)+sum(pairs[j][i] for i,j in combinations(G,2))
            local=tuple(q[j] for j in F)
            L=max([base]+[lower.get((v,),0) for v in local]+[lower.get(p,0) for p in combinations(local,2)])
            net=L-(cap+999999)//1000000-21416854202-budget
            if net<=0:
                weak+=1;bad.update(range(first,end+1,d))
            elif minimum is None or net<minimum:minimum=net
    assert set(n for n,p in zeros['pairs'])==bad
    proved=set()
    for p,row in sorted(((int(k),v) for k,v in zeros['lucas'].items())):
        if p==2:proved.add(p);continue
        factors=row['factors'];g=row['g']
        assert all(q in proved and e>=1 for q,e in factors)
        assert len({q for q,e in factors})==len(factors) and prod(q**e for q,e in factors)==p-1
        assert pow(g,p-1,p)==1 and all(gcd(pow(g,(p-1)//q,p)-1,p)==1 for q,e in factors)
        proved.add(p)
    assert all(p in proved and n-p in proved for n,p in zeros['pairs'])
    print('origin, end, d, fee, masks, failed masks, unique points, Lucas nodes, least positive remaining')
    print(origin,end,D,budget,seen,weak,len(bad),len(proved),minimum)
    print(sorted(bad))
if __name__=='__main__':main()
