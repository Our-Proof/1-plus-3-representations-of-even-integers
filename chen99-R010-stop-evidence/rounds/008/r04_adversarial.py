"""Finite adversarial checks for the ordinary sieve and the switched rough triples."""
from math import gcd, isqrt, prod

limit=9000
smallest=list(range(limit+1))
for p in range(2,isqrt(limit)+1):
    if smallest[p]==p:
        for n in range(p*p,limit+1,p):
            if smallest[n]==n:
                smallest[n]=p
primes=[p for p in range(2,limit+1) if smallest[p]==p]

def factors(n):
    out=[]
    while n>1:
        p=smallest[n]
        out.append(p)
        n//=p
    return out

def combination(n, N, z, y):
    fs=factors(n)
    if len(set(fs))<len(fs) or n<2 or min(fs)<z or len(fs)<=2:
        return None
    k=sum(z<=p<y and N%p!=0 for p in fs)
    coeff=2-k
    if len(fs)==3 and all(N%p for p in fs):
        if fs[0]>=y:
            coeff-=2
        elif fs[1]>=y:
            coeff-=1
    return coeff

assert 7446**157 < 17**500
clean_bad=[]; contaminated=[]
for N in sorted(set(range(4000,9001,40))|{7446}):
    for p in primes:
        if p<17:continue
        if p>N-2:break
        c=combination(N-p,N,3,17)
        if c is not None and c>0:
            row=(N,p,tuple(factors(N-p)),c)
            (clean_bad if N%p else contaminated).append(row)
assert not clean_bad and (7446,17,(17,19,23),2) in contaminated
print('unpaid positive false atoms',len(contaminated),'after excluding p|N',len(clean_bad))

# Enumerate all medium and large subsets; allow the finite mask to depend
# on the input, prefix and outer prime. Labels q=1, small q, large q are disjoint.
mid=(3,5,7); large=(11,13,17); qprime=(19,23,29,31)
def subsets(P):
    return [prod(p for j,p in enumerate(P) if mask>>j&1) for mask in range(1<<len(P))]
seen={}
for q in (1,)+qprime:
    for d in subsets(large):
        E=tuple(p for p in mid if (q+d)%p)
        for e in subsets(E):
            m=q*d*e
            assert m not in seen
            seen[m]=(q,d,e)
print('unique moduli with actual prefix-dependent menus',len(seen))

# lcm coefficients in the ordinary SELBERG branch cannot be priced as one.
# An arbitrary nontrivial squarefree prime j contributes three (d,e) pairs.
assert {(a,b) for a in (1,3) for b in (1,3) if a*b//gcd(a,b)==3}=={(1,3),(3,1),(3,3)}
