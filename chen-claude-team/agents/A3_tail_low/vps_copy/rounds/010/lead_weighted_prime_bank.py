"""A uniform weighted sieve with a fixed bank of prime addends and arbitrary even target."""
from functools import lru_cache
from math import isqrt

X = 10**11
SMALL = (3, 5, 7, 11, 13, 17, 19, 23, 29)
LEVEL = 100000
SCALE = 64

def primes_to(n):
    flags = bytearray([1]) * (n+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = bytes((n-p*p)//p+1)
    return (p for p in range(2, n+1) if flags[p])

def ceil_div(a, b):
    return -(-a//b)

def raw(d, phi):
    # Outward integer bounds on theta(X;d,a), for every reduced class a.
    if d <= LEVEL:
        error = ceil_div(2072*(isqrt(X)+1), 1000)
        return max(0, X//phi-error), ceil_div(X,phi)+error
    top = 26*ceil_div(X,d)
    bits = (X//d).bit_length()-1
    if bits > 0:
        # Montgomery--Vaughan: pi(X;d,a) < 2X/(phi(d) log(X/d)).
        # log 2 > 0.693, log X < 26.
        top = min(top, ceil_div(52000*X,693*bits*phi))
    return 0, top

@lru_cache(maxsize=8192)
def sift(d, phi, count):
    if d > LEVEL or count == 0:
        return raw(d,phi)
    r = SMALL[count-1]
    lo,hi = sift(d,phi,count-1)
    lost_lo,lost_hi = sift(d*r,phi*(r-1),count-1)
    return max(0,lo-lost_hi), hi-lost_lo

@lru_cache(maxsize=1)
def dyadic_masses():
    # Lower bounds for the dimension-two large-sieve weights, accumulated on
    # the blocks {1}, (1,2], (2,4], ... . The prime addend exceeds 8192.
    qmax = 8192
    scale = 1 << 30
    numer = [1]*(qmax+1)
    denom = [1]*(qmax+1)
    for p in primes_to(qmax):
        banned = 2 if p in SMALL else 1
        for q in range(p,qmax+1,p):
            numer[q] *= banned
            denom[q] *= p-banned
        for q in range(p*p,qmax+1,p*p):
            numer[q] = 0
    blocks = [0]*14
    for q in range(1,qmax+1):
        blocks[(q-1).bit_length()] += scale*numer[q]//denom[q]
    return blocks

@lru_cache(maxsize=8192)
def interval_cap(length,max_bits):
    blocks = dyadic_masses()
    scale = 1 << 30
    precision = 1 << 70
    best = length
    for u in range(1,max_bits+1):
        z = 1 << u
        # Montgomery--Vaughan Corollary 1. Round each block denominator up
        # in q and its contribution down; reciprocation gives an upper bound.
        lower = sum(2*precision*blocks[j]//(scale*(2*length+3*(1<<j)*z))
                    for j in range(u+1))
        if lower:
            best = min(best,precision//lower)
    return 26*best

def small_sieve_cap(d,r,y):
    count = ceil_div(X,d)
    step = 1 << max(0,count.bit_length()-5)
    rounded = ceil_div(count,step)*step
    # r is the only prime factor of d; staying below r makes each affine
    # residue map invertible without any target-specific mass correction.
    max_bits = min(13,(r-1).bit_length()-1,y.bit_length()-1)
    return interval_cap(rounded,max_bits)

def certify(cap, k, bits, use_mv=True):
    """Bound # witnesses with Omega(N-p)<k for X+Y<N<=cap (even)."""
    y = 1 << bits
    threshold = SCALE*k*bits - (cap**SCALE).bit_length()
    if threshold <= 0:
        raise ValueError("nonpositive charge per excluded complement")
    # Fix one reduced forbidden class at every small prime: N mod l if
    # nonzero, otherwise 1. This is a subset of genuinely rough complements
    # once p>y. All moduli encountered inside sift therefore use unit classes.
    root = sift(1,1,len(SMALL))[0] - 26*y
    total = powers = 0
    for r in primes_to(y):
        if r <= SMALL[-1]:
            continue
        rate = SCALE*bits - ((r**SCALE).bit_length()-1)
        # Capping a single charge at the bad-point threshold is valid:
        # either this charge alone suffices, or all charges are unchanged.
        rate = min(threshold,rate)
        d,phi = r,r-1
        while d <= cap:
            upper = sift(d,phi,len(SMALL))[1]
            if use_mv:
                upper = min(upper,small_sieve_cap(d,r,y))
            term = rate*upper
            total += term
            if d != r:
                powers += term
            d *= r
            phi *= r
    remaining = root - ceil_div(total,threshold)
    # On restricting p to >y, each p dividing N uses >bits binary digits.
    primitive = max(0,ceil_div(remaining,26)-(cap.bit_length()-1)//bits)
    return dict(upper=cap, k=k, Y=y, charge=threshold, root=root, total=total,
                repeated=powers, theta_lower=remaining, primitive=primitive)

if __name__ == '__main__':
    from argparse import ArgumentParser
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--cap', type=int, default=118097**4)
    parser.add_argument('--k', type=int, default=5)
    parser.add_argument('--bits', type=int, default=17)
    parser.add_argument('--no-mv', action='store_true', help='replay the BMOR/BT-only certificate')
    args=parser.parse_args()
    print(certify(args.cap,args.k,args.bits,not args.no_mv))
