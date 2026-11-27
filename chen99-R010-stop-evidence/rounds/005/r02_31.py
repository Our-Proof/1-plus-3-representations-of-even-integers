"""Finite classes for the full-interval p<=N-2, z=30000 bound."""
from collections import Counter
from math import gcd, prod
from r02_exceptions import A, B, certificates, trial_prime

M = 66_853_496_710
Q = tuple(q for q in range(37, 84) if trial_prime(q))
known = {37*k: value for k, value in certificates.items()}
known[59_967_010] = (113, [(2,2), (19,2), (13457,2), (78139,2)])

if __name__ == '__main__':
    assert M == prod(q for q in range(2,32) if q != 3 and trial_prime(q))
    hist = Counter()
    exceptions = set()
    for k in range(-(-A//M), B//M+1):
        if k % 3:
            factors = sum(k % q == 0 for q in Q)
            hist[factors] += 1
            if factors >= 4:
                exceptions.add(k)
    assert exceptions == set(known)
    assert hist == {0:80220, 1:17620, 2:1769, 3:109, 4:3}
    for k, (p, rows) in known.items():
        n = k*M - p
        F = prod(q for q,a in rows)
        assert len(set(q for q,a in rows)) == len(rows)
        assert trial_prime(p) and (n-1)%F == 0 and F*F > n
        for q, a in rows:
            assert trial_prime(q) and pow(a,n-1,n) == 1
            assert gcd(pow(a,(n-1)//q,n)-1,n) == 1
    print('class sizes by number of auxiliary factors, 0 through 4:', sorted(hist.items()))
    print('exceptional even integers:', sorted(k*M for k in known))
