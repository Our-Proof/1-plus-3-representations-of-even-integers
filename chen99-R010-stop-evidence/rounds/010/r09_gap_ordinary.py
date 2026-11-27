"""Small-prime wheel, exact CRT counts, and the single-gap obstruction for 3∤N."""
from functools import lru_cache
from math import gcd,isqrt,prod

H=4*10**18
B=401*10**16
G=1476
P=[q for q in range(2,98) if all(q%a for a in range(2,isqrt(q)+1))]

def omega(n):
    c=0
    for p in range(2,isqrt(n)+1):
        while n%p==0:
            n//=p
            c+=1
    return c+(n>1)

def obstruction():
    # d=9(2t+1)>9. Six odd primes correspond to a common shift of t.
    small=[5,7,11,13,17,19]
    w=prod(small)
    a=bytearray([1])*(w+81)
    for p in small:a[::p]=bytes((len(a)-1)//p+1)
    n=81
    run=sum(a[:n])
    m=run
    for j in range(w):
        run+=a[j+n]-a[j]
        m=min(m,run)
    debits=sum((n+q-1)//q for q in P if 19<q<=89)
    assert m==36 and debits==35
    print('wheel obstruction',w,m,debits,'survivors',m-debits)

def certificate(stop):
    ds=[d for d in range(3,G+2,2) if gcd(d,30)==1 and omega(d)>=3]
    assert ds==[343,539,637,833,847,931,1001,1127,1183,1309,1331,1421,1463]
    ps=[q for q in P if 7<=q<=stop]
    opts=[]
    mods=[30]
    for q in ps:
        groups={}
        for r in range(1,q):
            f=sum(1<<j for j,d in enumerate(ds) if r==d%q)
            groups.setdefault(f,[]).append(r)
        opts.append(tuple(groups.items()))
        mods.append(mods[-1]*q)
    inv=[pow(m,-1,q) for m,q in zip(mods,ps)]
    @lru_cache(None)
    def ways(i,bad):
        if i==len(ps):return int(not bad)
        return sum(len(rs)*ways(i+1,bad&~block) for block,rs in opts[i])
    full=(1<<len(ds))-1
    count=ways(0,full)
    print('initial',stop,mods[-1],count,flush=True)
    real=before=seen=0
    first=last=None
    Hplus=(H+mods[-1]-1)//mods[-1]
    extras=[q for q in P if stop<q<=89]
    def visit(i,bad,r):
        nonlocal real,before,first,last,seen
        if i==len(ps):
            assert bad==0
            seen+=1
            low=H+(r-H)%mods[-1]
            for n in range(low,B+1,mods[-1]):
                before+=1
                if all(n%q for q in extras):
                    real+=1
                    if first is None or n<first:first=n
                    if last is None or n>last:last=n
            return
        q=ps[i]
        for bits,residues in opts[i]:
            keep=bad&~bits
            if ways(i+1,keep):
                for t in residues:
                    visit(i+1,keep,r+mods[i]*((t-r)*inv[i]%q))
    visit(0,full,0)
    assert seen==count
    for n in [first,last]:
        if n is not None:
            assert n%30==0 and all(n%q for q in P if 7<=q<=89)
            assert all(any((n-d)%q==0 for q in ps) for d in ds)
    print('prime bound, selected residues, actual before/after excluding all q≤89, first,last',
          stop,count,before,real,first,last,flush=True)
    return real
if __name__=='__main__':
    obstruction()
    for p in (41,43):certificate(p)
