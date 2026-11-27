"""Exact compositeness verification for the entire 4096-bounded P1/P2 anchor family."""
from r05_rv_small import factors
from r05_dyadic import log
from collections import Counter
N=1000000000000000000000207207841418006988186595665453676224079086565283119838498209129217534501985169137304055438905406764
S=[a for a in range(3,4097,2) if len(factors(a)) in (1,2)]
Q=[q for q in range(3,282,2) if len(factors(q))==1]
assert len(S)==1378 and N%2==0 and 10**120<=N<11*10**119
assert log(10**120)[0]>276 and log(11*10**119)[1]<277
counts=Counter()
for a in S:
    p=N-a
    q=next((q for q in Q if p%q==0),None)
    if q is not None:
        assert 1<q<p and p%q==0
        counts['proper small divisor']+=1
    else:
        assert p>2 and pow(2,p-1,p)!=1
        counts['Fermat composite witness']+=1
assert sum(counts.values())==1378
print('N',N)
print('verified log range 276<log N<277; candidates',len(S),dict(counts))
