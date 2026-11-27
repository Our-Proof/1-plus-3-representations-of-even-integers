"""Small CRT certificates expanded by one residual bad complement.
Only integer arithmetic. At most one leftover after 41, finish using q=43..89.
"""
from functools import lru_cache
from math import gcd,prod
from r09_gap_ordinary import H,B,G,P,omega

DS=[d for d in range(3,G+2,2) if gcd(d,30)==1 and omega(d)>=3]
PS=[q for q in P if 7<=q<=41]
EX=[q for q in P if 41<q<=89]
M=30*prod(PS)
mods=[30]
opts=[]
for q in PS:
    g={}
    for a in range(1,q):
        bits=sum(1<<j for j,d in enumerate(DS) if a==d%q)
        g.setdefault(bits,[]).append(a)
    opts.append(tuple(g.items()))
    mods.append(mods[-1]*q)
inv=[pow(m,-1,q) for m,q in zip(mods,PS)]
extra_inv={q:pow(M,-1,q) for q in EX}

@lru_cache(None)
def ways(i,bad):
    if i==len(PS):return int(bad.bit_count()<=1)
    return sum(len(v)*ways(i+1,bad&~bits) for bits,v in opts[i])

seen=[0,0]
points=[0,0]
novel=0
first=last=None
by_q={q:0 for q in EX}

def visit(i,bad,r):
    global novel,first,last
    if i==len(PS):
        k=bad.bit_count();assert k<=1
        seen[k]+=1
        a=H+(r-H)%M
        if not k:
            points[0]+=sum(all(n%q for q in EX) for n in range(a,B+1,M))
            return
        d=DS[bad.bit_length()-1]
        # A distinct point may complete using several q. Partition by smallest q.
        found=set()
        for q in EX:
            if d%q==0:continue # exact F=empty requires N%q!=0
            t=(d-a)*extra_inv[q]%q
            for n in range(a+M*t,B+1,M*q):
                if n in found or any(n%v==0 for v in EX):continue
                found.add(n)
                by_q[q]+=1
                assert (n-d)%q==0
                if q>43:
                    # Bad d is not hit by q=43, so outside old certificate.
                    assert (n-d)%43
                    novel+=1
                    first=n if first is None else min(n,first)
                    last=n if last is None else max(n,last)
        points[1]+=len(found)
        return
    q=PS[i]
    for bits,residues in opts[i]:
        rem=bad&~bits
        if ways(i+1,rem):
            for a in residues:
                visit(i+1,rem,r+mods[i]*((a-r)*inv[i]%q))

if __name__=='__main__':
    cnt=ways(0,(1<<len(DS))-1)
    visit(0,(1<<len(DS))-1,0)
    assert sum(seen)==cnt
    assert points[0]==25329
    assert novel==sum(by_q[q] for q in EX if q>43)
    print('CRT classes by leftover count',seen,'points',points)
    print('unique earliest final q',by_q)
    print('novel beyond 43 certificate',novel,'novel endpoints',first,last,'union',224575+novel)
    for n in [first,last]:
        assert n%30==0 and all(n%q for q in PS+EX)
        assert all(any((n-d)%q==0 for q in PS+EX) for d in DS)
        assert any(all((n-d)%q for q in PS+[43]) for d in DS)
        print('endpoint divisors',n,[next(q for q in PS+EX if (n-d)%q==0) for d in DS])
