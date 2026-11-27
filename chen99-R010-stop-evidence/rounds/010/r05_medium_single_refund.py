"""Independent true one-hit lower bounds on R'' for direct medium pair refund."""
from r05_cubic_true_conv import Shape
from math import isqrt
from itertools import combinations
from r03_A12_tail_kernel import PS
from fractions import Fraction as F
flags=bytearray(b'\1')*98638;flags[:2]=b'\0\0'
for p in range(2,isqrt(98637)+1):
    if flags[p]:flags[p*p::p]=b'\0'*((98637-p*p)//p+1)
a=[n for n in range(5001,49943) if flags[n]];b=[n for n in range(50131,98638) if flags[n]]
CLO=41578064
# Only p <= 401, for each c the AB residue at p and mod3 fixed;
# deduct max occupancy of each of remaining four forbidden wheel classes.
lo={}
for p in [p for p in PS if 149<p<=401]:
    s=Shape((p,3));u=s.convolution(s.hist(a),s.hist(b));loss=[0]*s.n
    for r in (5,7,11,13):
        t=Shape((p,3,r));v=t.convolution(t.hist(a),t.hist(b))
        assert t.n==s.n*(r-1)
        for j in range(s.n):
            x=[v[j+k*s.n] for k in range(r-1)];assert sum(x)==u[j];loss[j]+=max(x)
    z=max(0,min(x-y for x,y in zip(u,loss)));lo[p]=z*CLO
    print('p',p,'AB min/max',min(u),max(u),'guaranteed after wheel',z,'F lower',lo[p],flush=True)
for lower in (850000,860000,870000,880000,890000,900000,950000):
    refund=sum((lo.get(p,0)//(q-1))+(lo.get(q,0)//(p-1)) for p,q in combinations([p for p in PS if p>149],2) if lower<=p*q<1000000)
    print('tail',lower,'true negative centered refunds',refund,flush=True)
