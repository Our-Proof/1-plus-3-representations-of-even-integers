"""Check the two-scale primes and 927-slot local window certificates; one process."""
from math import gcd, isqrt, prod
from pathlib import Path
import json

A = 142*10**18
P = 141999999999999999863
B = 101412319996363309069
H = 4*10**18
base = Path(__file__).resolve().parent
nodes = json.loads((base/'r03-two-scale.json').read_text())
proved = set()
for n, row in sorted((int(k),v) for k,v in nodes.items()):
    if n == 2:
        assert not row
    else:
        g, powers = row
        assert all(q in proved and e>=1 for q,e in powers)
        assert prod(q**e for q,e in powers) == n-1
        assert pow(g, n-1, n) == 1
        assert all(gcd(pow(g, (n-1)//q, n)-1,n) == 1 for q,e in powers)
    proved.add(n)
assert {P,B} <= proved and A-P == 137 and len(nodes) == 43
for K, cap, slack in [(54699201724036297,B,1722), (76591154261057159,P,1852)]:
    assert K in proved and 1854*K+1 <= cap and 3*K+3 <= H
    print('allowed additive slack',slack,'endpoint',K*P+3)

def good_windows(k, steps, modulus=1155, last=1148):
    bound = k*(1+2*last)+2*k+2*steps
    prime = bytearray([1])*(bound+1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(bound)+1):
        if prime[p]:
            prime[p*p::p] = bytes((bound-p*p)//p+1)
    wheel = [gcd(i,modulus)==1 for i in range(modulus)]
    max_start = []
    for r in range(k):
        bad = [j for j in range(last+1)
               if not any(prime[k*(2*j+1)+2*r+2*i] for i in range(steps+1))]
        high = 0
        for u in range(modulus):
            previous = -1
            for j in bad+[last+1]:
                if j<=last and not wheel[(2*u-1-2*j)%modulus]:
                    continue
                if j-previous-1 >= 927:
                    high = max(high,previous+1)
                    break
                previous = j
            else:
                raise ValueError((k,r,u))
        max_start.append(high)
    return max_start

for k, steps, wheel in [(3,14,1155),(5,16,1),(7,17,1)]:
    print(k,2*steps,k*A,good_windows(k,steps,wheel))

odd_primes = 0
for n in range(1,1000):
    v = 2*n+1
    odd_primes += all(v % d for d in range(2,isqrt(v)+1))
    assert 24*odd_primes >= n
