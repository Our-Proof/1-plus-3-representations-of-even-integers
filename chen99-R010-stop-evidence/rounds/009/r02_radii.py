"""Directed ideal main and selected prime Fourier coefficients of finite Selberg squares."""
from bisect import bisect_right
from math import gcd,isqrt
from pathlib import Path
import json
import sys
K=10**6;UNIT=10**15;HWT=10**12;z=5000;W=30030
targets=(17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89)
def make(R,deletion=False):
    spf=list(range(R+1))
    for p in range(2,isqrt(R)+1):
        if spf[p]==p:
            for k in range(p*p,R+1,p):
                if spf[k]==k:spf[k]=p
    den={1:1};phi={1:1};mu={1:1};factors={1:()};fullfac={1:()};large={1:0}
    for n in range(2,R+1):
        p=spf[n];q=n//p
        if p<=z and gcd(p,W)==1 and q in den and q%p:
            phi[n]=phi[q]*(p-1);den[n]=den[q]*(p-2);mu[n]=-mu[q]
            factors[n]=factors[q]+((p,) if p in targets else ())
            fullfac[n]=fullfac[q]+(p,)
            large[n]=p if p*p>R else large[q]
    vals=list(den);wt={q:HWT//den[q] for q in vals};G=sum(wt.values());lam={}
    for d in vals:
        gd=sum(wt[q] for q in vals[:bisect_right(vals,R//d)] if gcd(q,d)==1)
        lam[d]=mu[d]*(K*phi[d]*gd//(den[d]*G))
    assert lam[1]==K and UNIT%(K*K)==0
    rows=[(d,phi[d],lam[d],factors[d]) for d in vals if lam[d]]
    low={h:0 for h in targets};high=low.copy();ml=mh=0
    singles={};twins={}

    for i,(d,fd,ld,fs) in enumerate(rows):
        for e,fe,le,es in rows[:i+1]:
            g=gcd(d,e);fq=fd*fe//phi[g]
            coef=(UNIT//(K*K))*(1+(d!=e))*ld*le
            ml+=coef//fq;mh+=-((-coef)//fq)
            if deletion:
                single_cap=-(coef//fq)
                for r in fullfac[d]:
                    singles[r]=singles.get(r,0)+single_cap
                for r in fullfac[e]:
                    if r not in fullfac[d]:singles[r]=singles.get(r,0)+single_cap
                r,s=large[d],large[e]
                if r and s and r!=s:
                    if r>s:r,s=s,r
                    k=r*5001+s
                    twins[k]=twins.get(k,0)-((-coef)//fq)
            if fs or es:
                q=d//g*e;down=coef//q;up=-((-coef)//q)
                for h in fs:low[h]+=down;high[h]+=up
                for h in es:
                    if h not in fs:low[h]+=down;high[h]+=up
    if deletion:return singles,twins
    return {'R':R,'z':z,'support':len(rows),'pairs':len(rows)*(len(rows)+1)//2,
            'scale':UNIT,'main':[ml,mh],'gamma':{h:[low[h],high[h]] for h in targets}}
if __name__=='__main__':
    for R in (list(map(int,sys.argv[1:])) or [5000,10000,20000]):
        ans=make(R)
        path=Path(__file__).with_name(f'r02_radius{R}.json')
        path.write_text(json.dumps(ans,separators=(',',':'))+'\n')
        print(R,ans['support'],ans['main'],{k:ans['gamma'][k] for k in targets[:4]},flush=True)
