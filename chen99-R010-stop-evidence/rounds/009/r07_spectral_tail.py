"""Whole high-frequency bands of the radius-20000 Selberg square, pointwise."""
from bisect import bisect_right
from math import gcd, isqrt
from sys import argv

R, Z, K, B, W, CLASSES = 20_000, 5_000, 10**6, 401*10**16, 30_030, 1485
M = 10_079_503_918_050_280

def ceildiv(a,b):
    return -(-a//b)

def weights():
    rows = {1:(1,1,1,1)}
    sieve = list(range(R+1))
    for p in range(2,isqrt(R)+1):
        if sieve[p] == p:
            for j in range(p*p,R+1,p):
                if sieve[j]==j:
                    sieve[j]=p
    for n in range(2,R+1):
        p=sieve[n]
        q=n//p
        if p<=Z and gcd(W,p)==1 and q in rows and q%p:
            mu,ph,den,ab=rows[q]
            rows[n]=(-mu,ph*(p-1),den*(p-2),ab*(2*p-3))
    ds=list(rows)
    wt={d:10**12//rows[d][2] for d in ds}
    total=sum(wt.values())
    result=[]
    for d,(mu,ph,den,ab) in rows.items():
        g=sum(wt[e] for e in ds[:bisect_right(ds,R//d)] if gcd(d,e)==1)
        lam=mu*(K*ph*g//(den*total))
        if lam:
            result.append((d,lam,ph,ab,den))
    assert len(result)==len(ds)
    return result

def extra_sieve(ds,limit):
    scale=10**6
    def divisors_sum(n):
        return sum((t+n//t if t*t!=n else t) for t in range(1,isqrt(n)+1) if n%t==0)
    small=[(d,ph) for d,_,ph,_,_ in ds if d<=limit]
    mass=sum(scale//ph for d,ph in small)
    expense=sum(ceildiv(scale*divisors_sum(d),ph) for d,ph in small)
    excluded={d:sum(ceildiv(scale,ph) for v,ph in small if gcd(d,v)>1)
              for d,_,_,_,_ in ds}
    return scale,mass,expense,excluded

def run(step=10**6,minimum=0):
    ds=weights()
    idx=[r[0] for r in ds]
    unit,mass,expense,excluded=extra_sieve(ds,1100)
    _,wide_mass,wide_expense,wide_excluded=extra_sieve(ds,12000)
    bound=max(R*R//17,minimum-1)
    bands={}
    for i,(d,ld,phd,ad,dd) in enumerate(ds):
        for j in range(bisect_right(idx,bound//d),i):
            e,le,phe,ae,de=ds[j]
            if gcd(d,e)>1:
                continue
            h=e*d
            sign=1 if ld*le>0 else -1
            absval=ad*ae
            x=ceildiv(B,W*h)
            cellcap=CLASSES*x
            retained=mass-excluded[d]-excluded[e]
            assert retained>0
            newcap=CLASSES*min(x,ceildiv(x*unit,retained)+ceildiv(expense**2,retained**2))
            # Exactly (absval+sign)/2 is the sum of the retained local magnitudes.
            intrinsic=cellcap*((absval+sign)//2)
            refined=newcap*((absval+sign)//2)
            wide_g=wide_mass-wide_excluded[d]-wide_excluded[e]
            assert wide_g>0
            wide_cap=min(newcap,ceildiv(CLASSES*B*unit,W*h*wide_g)
                              +ceildiv(15*wide_expense**2,wide_g**2))
            assert wide_cap*phd*phe>=M
            nopair=wide_cap*dd*de
            best=wide_cap*((absval+sign)//2)-max(0,nopair-M)
            if sign<0:
                intrinsic+=ceildiv(M,phd*phe)
                refined+=ceildiv(M,phd*phe)
                best+=ceildiv(M,phd*phe)
            paid=ceildiv(2*abs(ld*le)*intrinsic,K*K*h)
            key=h//step*step
            b=bands.setdefault(key,[0,0,0,0])
            b[0]+=paid
            b[1]+=1
            b[2]+=ceildiv(2*abs(ld*le)*refined,K*K*h)
            b[3]+=ceildiv(2*abs(ld*le)*best,K*K*h)
    print('h_from plain_cost pairs sifted_cost wheel_cost')
    s=n=t=w=0
    for key in sorted(bands,reverse=True):
        v,k,new,wide=bands[key]
        s+=v
        n+=k
        t+=new
        w+=wide
        print(key,s,n,t,w)
def wheel_audit():
    w=5005
    inc=[w*(gcd(r*(r-1),w)==1)-CLASSES for r in range(w)]
    largest=(0,0)
    for v in range(1,(w+1)//2):
        if gcd(v,w)>1:
            continue
        r=s=lo=hi=0
        for _ in range(w):
            s+=inc[r]
            if s>hi:
                hi=s
            elif s<lo:
                lo=s
            r+=v
            if r>=w:
                r-=w
        assert s==0
        if hi-lo>largest[0]:
            largest=(hi-lo,v)
    print('wheel span, unit step, discrepancy ceiling',*largest,ceildiv(largest[0]+CLASSES,w))
    assert largest==(70510,239)

def check_signs():
    primes=(17,19,23)
    h=17*19*23
    units=[r for r in range(h) if gcd(r,h)==1]
    candidates=[u for u in units if (u%7 in (1,3) or u%31==2)]
    for bits in range(8):
        n=1
        for i,p in enumerate(primes):
            if bits & (1<<i):
                n*=p
        def signed(r):
            out=1
            for p in primes:
                out*=1-p if (r-n)%p==0 else 1
            return out
        phi=len(units)
        j=gcd(n,h)
        phj=sum(gcd(r,j)==1 for r in range(1,j+1))
        a=mu=1
        for p in primes:
            if j%p:
                a*=2*p-3
                mu=-mu
        expected=phj*(a+mu)//2
        assert sum(max(0,signed(r)) for r in units)==expected
        # Input one occurrence per selected unit. Compare to the same centered average.
        exact=phi*sum(signed(r) for r in candidates)-len(candidates)*sum(signed(r) for r in units)
        nohits=(17-2)*(19-2)*(23-2)
        fullpositive=((2*17-3)*(2*19-3)*(2*23-3)-1)//2
        bound=fullpositive-max(0,nohits-len(candidates))+ceildiv(len(candidates),phi)
        assert exact<=phi*bound
        if j==h:
            assert exact==0
    print('verified 8 shift masks on',len(units),'unit classes and',len(candidates),'candidate residues')

if __name__=='__main__':
    if '--wheel' in argv:
        wheel_audit()
    elif '--check' in argv:
        check_signs()
    else:
        run(*(int(v) for v in argv[1:]))
