"""Elementary paired certificates when a large, factored divisor of N is known."""
from math import gcd, prod
from lead_dyadic import lucas_trace


def verify(n, factors, a, w, t):
    # The supplied prime factors are small enough for direct trial division.
    from math import isqrt
    if not factors or any(s < 2 or e < 1 or any(s % j == 0 for j in range(2, isqrt(s)+1))
                          for s, e in factors.items()):
        return False
    m = prod(s**e for s, e in factors.items())
    p, q = a*m + 1, n-a*m-1
    if min(p, q) <= 2 or n % m or (m-1)**2 <= n or gcd(t*t-4,q) != 1:
        return False
    if pow(w,p-1,p) != 1 or lucas_trace(q+1,t,q) != 2 % q:
        return False
    return all(gcd(pow(w,(p-1)//s,p)-1,p) == 1 and
               gcd(lucas_trace((q+1)//s,t,q)-2,q) == 1 for s in factors)


def find_small_example(n, factors):
    m = prod(s**e for s, e in factors.items())
    for a in range(1,200000):
        p, q = a*m+1, n-a*m-1
        if min(p,q) <= 2:
            break
        if pow(2,p-1,p) != 1 or pow(2,q-1,q) != 1:
            continue
        w = next((w for w in range(2,101) if pow(w,p-1,p) == 1 and
                  all(gcd(pow(w,(p-1)//s,p)-1,p) == 1 for s in factors)), None)
        if w:
            for t in range(3,101):
                if verify(n,factors,a,w,t):
                    return a,w,t
    raise ValueError('search limit')


if __name__ == '__main__':
    for n,factors in [(2*3**40,{3:21}),(6**26,{2:14,3:14}),(10**21,{2:11,5:11})]:
        a,w,t=find_small_example(n,factors)
        print(n,factors,a,w,t)
