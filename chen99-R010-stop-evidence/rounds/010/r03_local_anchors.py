"""Strengthened local model retaining every true small prime <=200000."""
from fractions import Fraction as F
from math import gcd, isqrt, prod
from r03_ordinary import H, D, N, PRIMES, R, log_brackets, gap_certificate

B=2*10**5
L=B*B
BUFFER=2000
P=tuple(p for p in range(2,90) if all(p%d for d in range(2,isqrt(p)+1)))
W=prod(P)


def wheel_lemma():
    # Independent direct certificate for any interval of 81 parameters.
    S=(5,7,11,13,17,19)
    period=prod(S)
    w=bytearray(b'\x01')*(period+81)
    for p in S:
        w[::p]=bytes((len(w)-1)//p+1)
    cur=worst=sum(w[:81])
    for j in range(period):
        cur+=w[j+81]-w[j]
        worst=min(worst,cur)
    debt=sum((81+p-1)//p for p in P if p>19)
    assert (period,worst,debt)==(1616615,36,35)
    print('81-parameter universal wheel certificate:',period,worst,debt)


def finite_bridge():
    # In terms of complement d, every admissible point across zero.
    ds=[d for d in range(-3000,4001)
        if gcd(N-d,W)==1 and (d<=1 or (d>=27 and d%9==0))]
    ans=ds[0],ds[-1],max(b-a for a,b in zip(ds,ds[1:]))
    assert ans==(-2999,3987,126)
    print('near-zero bridge',ans)


def main():
    assert N%3!=0 and 2*H>N and H<N-L-BUFFER<N+BUFFER<H+D
    assert B*B+B<N and B<H
    gap_certificate(50450)
    wheel_lemma()
    finite_bridge()
    lo,hi=log_brackets()
    density=F(48*50450,210*R)
    base=D*max(abs(lo*density-1),abs(hi*density-1))+44*16*50450
    # Signed insertion/deletion difference cannot exceed the larger mass.
    old=(density*(L+2*BUFFER+1)+16*50450).__ceil__()
    new=(L+BUFFER-27)//18+1+BUFFER+2
    changed=44*max(old,new)
    johnston_floor=2*10**9*lo**2/(8*F(22,7))
    assert base+changed<144*10**9<johnston_floor
    assert base+changed+F(D,110)<19*10**12
    print('old/new local counts',old,new,'weighted change',changed,
          'smooth discrepancy ceiling',(base+changed).__ceil__(),
          'Johnston floor',johnston_floor.__floor__())
    b=860000
    ell=b*b
    assert H<N-ell-BUFFER<N+BUFFER<H+D and ell+b<N
    wheel_density=prod(F(q-1,q) for q in P if q>=5)/18
    nprimes=sum(q>=5 for q in P)
    assert nprimes==22 and wheel_density<density
    # Exact unweighted CRT discrepancies, then partial summation for q=1,2.
    e=16*50450+2**nprimes+2
    smooth12=base+(density-wheel_density)*ell*hi+44*(e+4001)
    assert smooth12<144*10**9<johnston_floor
    # Every other reduced AP has absolute change no larger than either
    # full old or full new mass on the modified support.
    old_count=(density*(ell+2*BUFFER+1)+16*50450).__ceil__()
    new_count=(wheel_density*(ell+BUFFER+1)+2**nprimes+BUFFER+2).__ceil__()
    allq=base+F(D,110)+44*max(old_count,new_count)
    assert allq<19*10**12
    print('B=860000: q=1,2 discrepancy ceiling',smooth12.__ceil__(),
          'other AP ceiling',allq.__ceil__(), 'old/new counts',old_count,new_count)

if __name__=='__main__': main()
