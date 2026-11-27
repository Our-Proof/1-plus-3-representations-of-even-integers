"""A3 independent check of the Selberg denominator constant used by VPS99:
   G2(R) = sum_{d<=R, d odd squarefree} prod_{p|d} 1/(p-2)  ?>=  (log R + 1.2703 - (17/.757) R^{-1/3}) * .757...
   i.e. 2*C2*G2(R) - log R -> c0 with claimed c0 = 1.27036283 (2*C2 = 1.3203236316..., 1/(2C2)=0.757392...).
usage: python a3_selberg_G2.py [RMAX=3000000]"""
import sys, math
from fractions import Fraction
R = int(sys.argv[1]) if len(sys.argv) > 1 else 3000000
spf = list(range(R+1))
i = 2
while i*i <= R:
    if spf[i] == i:
        for j in range(i*i, R+1, i):
            if spf[j] == j: spf[j] = i
    i += 1
h = [0.0]*(R+1); h[1] = 1.0
TWOC2 = 1.3203236316937391
tot = 0.0; comp = 0.0
checks = {10**k for k in range(2, 8)} | {R, 3*10**5, 3*10**4, 2*10**6}
worst = None
for d in range(1, R+1, 2):
    if d > 1:
        p = spf[d]; m = d//p
        h[d] = 0.0 if m % p == 0 else h[m]/(p-2)
    y = h[d]-comp; t = tot+y; comp = (t-tot)-y; tot = t
    if d >= 1001:
        # value just before the next odd d (worst case for a lower bound): use R = d+2-epsilon -> log(d+2)
        c = TWOC2*tot - math.log(d+2)
        claim = 1.2703 - (17/.757)*(d+2)**(-1/3)
        gap = c - claim
        if worst is None or gap < worst[0]: worst = (gap, d, c, claim)
    if d in checks or d+1 in checks:
        print('R=%9d  G2=%.9f  2C2*G2-logR=%.8f' % (d, tot, TWOC2*tot-math.log(d)))
print('min over 1001<=R<=%d of [2C2*G2(R)-log R] - [1.2703-(17/.757)R^(-1/3)] = %.6f at d=%d (c=%.6f, claim=%.6f)' % (R, *worst))
