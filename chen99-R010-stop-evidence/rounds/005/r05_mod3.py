"""Class-specific short-interval Buchstab bounds with an explicit progression cap."""
from decimal import Decimal, localcontext
from math import isqrt
import sys

LEFT, RIGHT = 4 * 10**18, 401 * 10**16
WIDTH = 399 * 10**16
SPAN = WIDTH - 2
J = 95_268_836_613_377_818
Z = 50_000


def weights(p):
    with localcontext() as ctx:
        ctx.prec = 45
        # ln(p) is correctly rounded. Additional whole thousandth is taken
        # after rounding for each log to dominate all intermediate errors.
        lp = Decimal(p).ln().next_plus()
        raw = int(1000 * lp) + 1
        disc = int(1000 * lp * (p-2) / (p-1)) + 1
        # Certify both integer choices with exact arithmetic independent of
        # whether an intermediate nearest rounding was down or up.
        upper = (lp * 1000).next_plus()
        assert Decimal(raw) >= upper
        assert Decimal(disc)*(p-1) >= (upper*(p-2)).next_plus()
    return raw, disc


def prime_list(limit):
    flags = bytearray([1]) * (limit+1)
    flags[:2] = bytes(2)
    for p in range(2,isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p in range(3,limit+1,2) if flags[p]]


def integral_lower():
    with localcontext() as ctx:
        ctx.prec = 70
        prev = RIGHT-WIDTH
        total = 0
        for j in range(1,65):
            end = RIGHT-WIDTH+j*SPAN//64
            total += int((Decimal(end-prev)/Decimal(end).ln().next_plus()).next_minus())
            prev = end
        return total


def certify(omit, anchor, cutoffs, *, full=False):
    # anchor=3 is the unique possible p mod 3 when 3 does not divide N.
    primes = [p for p in prime_list(max(cutoffs)) if p not in omit and p!=anchor]
    mass = 95_650_000_000_000_000 if full else J
    width = RIGHT if full else SPAN
    plain, slope = (3_875_000_000, 463_000) if full else (4_130_000_000, 497_000)
    logs = [weights(p) for p in primes]
    with localcontext() as ctx:
        ctx.prec = 70
        log_span = int(1000*Decimal(width).ln().next_minus())
    a0, b0 = (weights(3) if anchor == 3 else (0,0))
    def bounds(d,f,l,b,j,need_lower):
        err = plain+slope*b
        if need_lower:
            s = mass//f-err
        else:
            s = (mass+f-1)//f+err
            if l<log_span:
                cap = (2000*width)//(f*(log_span-l))+1
                if cap<s:
                    s=cap
        for i in range(j):
            if need_lower and s<=0:
                return 0
            p=primes[i]
            nf=f*(p-1); nl=l+logs[i][0]; nb=b+logs[i][1]
            if not need_lower and mass//nf <= plain+slope*nb:
                break
            s-=bounds(d*p,nf,nl,nb,i,not need_lower)
        return max(0,s)
    f0=2 if anchor==3 else 1
    total=bounds(anchor,f0,a0,b0,0,True)
    i=0
    for z in cutoffs:
        while i<len(primes) and primes[i]<=z:
            p=primes[i]; l,b=logs[i]
            total-=bounds(anchor*p,f0*(p-1),a0+l,b0+b,i,False)
            i+=1
        print("cutoff, lower",z,max(0,total-(z if full else 0)),flush=True)


if __name__ == "__main__":
    assert integral_lower() >= J
    case = sys.argv[1] if len(sys.argv)>1 else '41_except_3'
    if case == '41_except_3':
        certify(set(prime_list(41))-{3},3,[10_000,20_000,30_000,50_000])
    elif case == '37_except_3':
        certify(set(prime_list(37))-{3},3,[50_000])
    elif case == 'full_31_except_3':
        certify(set(prime_list(31))-{3},3,[30_000,35_000,40_000,50_000],full=True)
    elif case == '41_except_5':
        certify(set(prime_list(41))-{5},1,[50_000])
    elif case == '41_except_7':
        certify(set(prime_list(41))-{7},1,[50_000])
    elif case == 'mod3_zero':
        certify({3},1,[5_000,10_000,20_000])
    elif case == 'mod3_nonzero':
        certify(set(),3,[5_000,10_000,20_000])
    else:
        raise ValueError(case)
