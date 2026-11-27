"""Integer Buchstab replay for a one-sided, tapered von Mangoldt measure."""
from math import isqrt
import sys

A, B = 4*10**18, 401*10**16
MASS = (A-2)*101//(102*43)


def primes(z):
    bits = bytearray([1])*(z+1)
    for p in range(2,isqrt(z)+1):
        if bits[p]:
            bits[p*p::p] = bytes((z-p*p)//p+1)
    return [p for p in range(3,z+1,2) if bits[p]]


def certify(known, cutoffs, anchor=1):
    ps = [p for p in primes(max(cutoffs)) if p not in known and p != anchor]

    def error(d):
        assert d < 2**60
        return 550_000_000 + 90_000_000*(d-1).bit_length()

    def cap(d, f, factors):
        k = (d-1).bit_length()
        result = min((MASS+f-1)//f + error(d), B//d+1)
        if 420>7*k:
            # For a squarefree odd modulus all reduced classes have at most
            # 2**factors square roots. Every cube or higher power is charged.
            extra = 2_000_000 + (2**factors)*(2_003_000_000//d+1)
            bt = (20*B)//(f*(420-7*k))+1
            result=min(result,bt+extra)
        return result

    def upper(d,f,factors,end):
        result=cap(d,f,factors)
        for i in range(end):
            p=ps[i]
            nd,nf=d*p,f*(p-1)
            if MASS//nf<=error(nd):
                break
            result-=lower(nd,nf,factors+1,i)
        return max(0,result)

    def lower(d,f,factors,end):
        result=MASS//f-error(d)
        for i in range(end):
            if result<=0:
                return 0
            p=ps[i]
            result-=upper(d*p,f*(p-1),factors+1,i)
        return max(0,result)

    f,omega=(1,0) if anchor==1 else (anchor-1,1)
    total=MASS//f-error(anchor)
    i=0
    for z in cutoffs:
        while i<len(ps) and ps[i]<=z:
            p=ps[i]
            total-=upper(anchor*p,f*(p-1),omega+1,i)
            i+=1
        print("cutoff, lower",z,max(0,total-z-2_005_000_000),flush=True)


if __name__=="__main__":
    threshold=int(sys.argv[1]) if len(sys.argv)>1 else 19
    cutoffs=list(map(int,sys.argv[2:])) or [40_000]
    certify(set(primes(threshold)),cutoffs)
