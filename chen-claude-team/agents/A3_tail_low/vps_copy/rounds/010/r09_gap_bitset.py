"""Bitsets count a whole residue progression after low-prime CRT, with no scan.
All positions counted must avoid every auxiliary prime dividing N itself.
Novelty compared with all earlier q41/one-rem and q37/two-rem branches is exact.
"""
from functools import lru_cache
from math import gcd,prod
from r09_gap_ordinary import H,B,G,P,omega
import sys
DS=[d for d in range(3,G+2,2) if gcd(d,30)==1 and omega(d)>=3]

def run(stop,k):
    ps=[q for q in P if 7<=q<=stop]
    qs=[q for q in P if stop<q<=89]
    mods=[30]
    opts=[]
    for q in ps:
        g={}
        for a in range(1,q):
            bits=sum(1<<j for j,d in enumerate(DS) if a==d%q)
            g.setdefault(bits,[]).append(a)
        opts.append(tuple(g.items()))
        mods.append(mods[-1]*q)
    M=mods[-1]
    inv=[pow(m,-1,q) for m,q in zip(mods,ps)]
    invq={q:pow(M,-1,q) for q in qs}
    nmax=(B-H)//M+1
    # K-bit progression masks. Generate one class geometrically, then shift.
    blocks={}
    for q in qs:
        geom=((1<<(q*((nmax+q-1)//q)))-1)//((1<<q)-1)
        blocks[q]=tuple(geom<<a for a in range(q))
    @lru_cache(None)
    def ways(i,bad):
        if i==len(ps):return int(bad.bit_count()==k)
        return sum(len(rs)*ways(i+1,bad&~mask) for mask,rs in opts[i])
    seen=total=0
    lo=hi=None
    def visit(i,bad,r):
        nonlocal seen,total,lo,hi
        if i==len(ps):
            seen+=1
            a=H+(r-H)%M
            n=(B-a)//M+1
            assert 0<n<=nmax
            eligible=(1<<n)-1
            ds=[d for j,d in enumerate(DS) if bad>>j&1]
            assert len(ds)==k
            hits=[0]*k
            # r37-residual=2 branch must remain two after prime 41;
            # r31-residual=3 branch must remain three after 37, at least two after 41.
            hit41=[];hit43=[];hit37=[]
            for q in qs:
                t=invq[q]
                eligible&=~blocks[q][(-a*t)%q]
                for j,d in enumerate(ds):
                    cur=blocks[q][((d-a)*t)%q]
                    hits[j]|=cur
                    if q==37:hit37.append(cur)
                    if q==41:hit41.append(cur)
                    if q==43:hit43.append(cur)
            for hit in hits:eligible&=hit
            if k==2 and stop==37:
                # At least 2 bad remain after 41, otherwise oneleft accepts.
                assert len(hit41)==2
                eligible&=~(hit41[0]|hit41[1])
            elif k==3 and stop==31:
                # Exactly 3 remain after 37 to exclude r37 branch.
                eligible&=~(hit37[0]|hit37[1]|hit37[2])
                # At most one of the three may be removed by 41.
                eligible&=~((hit41[0]&hit41[1])|(hit41[0]&hit41[2])|(hit41[1]&hit41[2]))
            else:raise ValueError((stop,k))
            # Exclude old43 branch: every bad d covered by 41 or 43 (or 37 already excluded).
            old43=hits[0]|~hits[0]
            for u,v in zip(hit41,hit43):old43&=u|v
            eligible&=~old43
            total+=eligible.bit_count()
            if eligible:
                x=a+M*((eligible&-eligible).bit_length()-1)
                y=a+M*(eligible.bit_length()-1)
                lo=x if lo is None else min(lo,x)
                hi=y if hi is None else max(hi,y)
            return
        q=ps[i]
        for bits,rs in opts[i]:
            rem=bad&~bits
            if ways(i+1,rem):
                for t in rs:
                    visit(i+1,rem,r+mods[i]*((t-r)*inv[i]%q))
    nclass=ways(0,(1<<len(DS))-1)
    visit(0,(1<<len(DS))-1,0)
    assert seen==nclass
    for n in (lo,hi):
        if n:
            assert H<=n<=B and n%30==0 and all(n%q for q in ps+qs)
            left=lambda z:[d for d in DS if all((n-d)%q for q in ps+qs if q<=z)]
            assert len(left(stop))==k and len(left(41))>=2 and len(left(43))>=1 and not left(89)
            if stop==31:assert len(left(37))==3
    print('stop, rem, CRT classes, progression bound, novel count, first,last',stop,k,seen,nmax,total,lo,hi,flush=True)
    return total

if __name__=='__main__':
    for s,k in [(37,2),(31,3)]:
        run(s,k)
