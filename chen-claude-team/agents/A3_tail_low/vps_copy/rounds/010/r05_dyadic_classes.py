"""A separate ordinary-theta lower bound for every exact even residue modulo 30030."""
from r05_rescue import W,Q,units,solve,sieve_roots
from r05_dyadic import F,log,Xmin,eps,eta,ceil,decimals
from math import prod,gcd

def uniform_caps():
    _,m=sieve_roots(); inv=pow(W,-1,101);cap=6
    for a in units:
        rows=[(a,r,a+W*((r-a)*inv%101)) for r in range(1,101)]
        while solve(rows,m,cap) is None: cap-=1
    print('uniform 17-backup per b over all 5760 base-d residue classes',cap,flush=True)
    return cap

def arithmetic(cap):
    p=(3,5,7,11,13); rate=[]
    up=F(ceil((67+log(F(2,101))[1])*10**8),10**8)
    for mask in range(32):
        # Bits denote small primes which divide s; they impose no exclusion on the shifted prime.
        active=[t for i,t in enumerate(p) if not (mask>>i)&1]
        good=prod(F(t-2,t-1) for t in active)
        rest=[t for t in active if t!=3]
        # All terms are reduced single classes, with modulus 3 present iff 3 is active.
        # If 15015 is present it occurs with positive sign in the lower inclusion bound.
        omit=(len(active)==5)
        nterms=(1<<len(rest))-int(omit)
        phi=5760
        main=good-(F(1,phi) if omit else 0)
        err=3*F(nterms,840*37)+3*eta/37**3
        # The q=1 term, when present, is already covered by the plain theta error.
        f=(1-eps)*main-err
        a_s=phi*good
        assert a_s.denominator==1
        x=F(2*W*(100+cap),101)*f/(a_s*up*(1+F(2*W,Xmin)))
        rate.append((x,mask))
    print('worst lower per exact even class; mask of divisible primes',decimals(min(rate)[0]),min(rate)[1])
    assert min(rate)[0]>F(1,14)
    return min(rate)[0]
if __name__=='__main__':
    print('with no fallback:',decimals(arithmetic(0)),flush=True)
    arithmetic(uniform_caps())
