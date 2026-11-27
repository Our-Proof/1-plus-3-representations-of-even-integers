"""Independent low-window count, by disjoint first hits and Newton's identities."""
from bisect import bisect_right
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod

A, B, Z = 4*10**18, 401*10**16, 40000
M = 95650*10**12

def primes_to(x):
    s = bytearray(b'\1') * (x+1)
    for p in range(2, isqrt(x)+1):
        if s[p]:
            s[p*p::p] = bytes((x-p*p)//p+1)
    return [p for p in range(2, x+1) if s[p]]

def two_power_log(d):
    return (d-1).bit_length()

def check_normalization():
    def log_bounds(n):
        def atanh_pair(t):
            lo = 2*sum(t**j/j for j in range(1,14,2))
            return lo, lo + 2*t**15/(15*(1-t*t))
        k = n.bit_length()-1
        lower_two, upper_two = atanh_pair(F(1,3))
        a,b = atanh_pair(F(n-2**k,n+2**k))
        return k*lower_two+a,k*upper_two+b
    assert 42<log_bounds(A-2)[0] and log_bounds(B)[1]<43
    t=F(4284,100)
    assert log_bounds(A-2)[1]<t
    assert (A-2)*(1/t+1/t**2+2/t**3)-100>M
    assert 2005000000**2>B and Z**5>B
    pi_lower=F(314,100)
    assert 43/(8*pi_lower)+1/(4*pi_lower)+F(6,42)<2
    assert 1/(2*pi_lower)+F(3,42)<F(24,100)

def lower(d, phi):
    return max(0, M//phi-4010000000-336840000*two_power_log(d))

def upper(d, phi):
    k = two_power_log(d)
    value = min(B//d+1, (M+phi-1)//phi+4010000000+336840000*k)
    if 420>7*k:
        value = min(value, 20*B//(phi*(420-7*k))+1)
    return value

def survivors(extra, primes):
    P = [p for p in primes if 29<p<=Z and p!=extra]
    def firsthit(d, ph, j, lower_side):
        v = (lower if lower_side else upper)(d, ph)
        for k in range(j):
            if lower_side and v<=0: return 0
            r=P[k]
            if not lower_side and lower(d*r,ph*(r-1))==0: break
            v -= firsthit(d*r,ph*(r-1),k,not lower_side)
        return max(v,0)
    total = lower(1,1)-Z
    squared_gain = 0
    for j,d in enumerate(P):
        limit = firsthit(d,d-1,j,False)
        best = limit
        single = 0
        double = 0
        for k,r in enumerate(P[:min(24,j)]):
            dr, phi = d*r, (d-1)*(r-1)
            if not lower(dr,phi): break
            single += lower(dr,phi)
            double += 2*sum(upper(dr*s,phi*(s-1)) for s in P[:k])
            best = min(best, upper(d,d-1) - single**2//(single+double))
        squared_gain += limit-best
        total -= best
    return total,squared_gain

def max_count(x, primes):
    if x<=2000000:
        return bisect_right(primes,x)
    k=x.bit_length()-1
    t=F(x-2**k,x+2**k)
    # Keeping the positive term of degree eleven tightens Dusart's majorant.
    lower_log=k*F(693147,10**6)+2*sum(t**j/j for j in range(1,12,2))
    return int(x/(lower_log-F(11,10)))

def tail(degree, primes):
    costs=[]
    u,v=Z,1
    previous=bisect_right(primes,Z)
    while Z**(degree-1)*u < B*v:
        u*=257
        v*=256
        x=min((u-1)//v,(B-1)//Z**(degree-1))
        nxt=max(max_count(x,primes),previous)
        costs.append(nxt-previous)
        previous=nxt
    # Truncate at per-degree budget.  Reuse the (exact) geometric length above.
    cap=len(costs)-1
    digit=1<<160
    assert degree*(1+sum(costs))**degree<digit
    mask=(1<<(160*(cap+1)))-1
    H=[1]
    for n in range(1,degree+1):
        rhs=0
        for j in range(1,n+1):
            terms=bytearray(20*(cap+1))
            for i in range(cap//j+1):
                b=20*i*j
                terms[b:b+20]=costs[i].to_bytes(20,'little')
            rhs+=(H[n-j]*int.from_bytes(terms,'little')) & mask
        # Every coefficient is divisible by n. Divide before truncating.
        assert rhs%n==0
        H.append((rhs//n)&mask)
    return H[-1]%(digit-1)

def main():
    check_normalization()
    P=primes_to(2000000)
    bad=[tail(k,P) for k in (3,4)]
    print('bad',bad,flush=True)
    modulus=prod(p for p in P if p<=29)
    def count(ds):
        m=modulus*prod(ds)
        return B//m-(A-1)//m
    for q in (43,41,37):
        s,g=survivors(q,P)
        print('q modulus n rough improvement net',q,q*modulus,count([q]),s,g,s-sum(bad),flush=True)
    for qs in [(37,41,43),(31,37,41,43)]:
        print('union',qs,sum((-1)**(k-1)*sum(count(v) for v in combinations(qs,k)) for k in range(1,len(qs)+1)))
if __name__=='__main__':
    main()
