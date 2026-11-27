"""Directed bounds for the single conductor-17 Selberg coefficient used by route 05."""
from math import gcd,isqrt
from pathlib import Path
import json
R=5000;W=30030;S=10**12;K=10**6;T=10**15
def gamma17(conductor=17):
    spf=list(range(R+1))
    for p in range(2,isqrt(R)+1):
        if spf[p]==p:
            for j in range(p*p,R+1,p):spf[j]=p
    den={1:1};phi={1:1};mu={1:1}
    for v in range(2,R+1):
        p=spf[v];u=v//p
        if gcd(p,W)==1 and u in den and u%p:den[v]=den[u]*(p-2);phi[v]=phi[u]*(p-1);mu[v]=-mu[u]
    wt={v:S//den[v] for v in den};g=sum(wt.values())
    lam={d:mu[d]*(K*phi[d]*sum(wt[q] for q in wt if q*d<=R and gcd(q,d)==1)//(den[d]*g)) for d in den}
    lo=hi=0
    vv=list(den)
    for i,d in enumerate(vv):
        for e in vv[:i+1]:
            if (d%conductor)*(e%conductor):continue
            q=(d//gcd(d,e))*e
            a=(1+(e!=d))*lam[d]*lam[e]*T
            lo+=a//(q*K*K);hi+=-((-a)//(q*K*K))
    return lo,hi
if __name__=='__main__':
    from fractions import Fraction as F
    from math import ceil
    data=json.loads(Path(__file__).with_name('r02_middle.json').read_text())['parts'][-1]
    lo,hi=gamma17()
    print('gamma interval / 1e15',lo,hi)
    gamma=F(-lo,T)
    remaining=10229622480749400-data['wheel_min']
    uniform=ceil(gamma*17*(-data['delta16_min'])/16)
    total=uniform+ceil(gamma*17*remaining/16)
    rs=17*int(data['max_sum_delta16_squares'])
    root=isqrt((rs+255)//256)+1
    print('pilot one-sided cap, missing population cap, one-sided conductor bound',uniform,remaining,total)
    print('pilot E17 root cap, peak absolute bound',root,ceil(gamma*17*max(-data['delta16_min'],data['delta16_max'])/16))
