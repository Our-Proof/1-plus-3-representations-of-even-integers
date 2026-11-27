import sys, math
sys.dont_write_bytecode=True
sys.path.insert(0, r'e:\code\chen\chen-claude-team\review_1plus2\snapshot')
import numpy as np
from fractions import Fraction as Q
from finite import harmonic_bin_error, theta_error
from conversion import prime_moment_floor, prime_moment_ceiling
from bounds import SCALE
LIM=30_000_000
s=np.ones(LIM+1,bool); s[:2]=False
for i in range(2,int(LIM**.5)+1):
    if s[i]: s[i*i::i]=False
ps=np.nonzero(s)[0].astype(np.float64)
cum1=np.cumsum(1/ps); cumP=np.cumsum(ps)
def S(x):   # sum 1/p, p<=x
    i=np.searchsorted(ps,x,side='right'); return cum1[i-1] if i>0 else 0
def Pm(x):
    i=np.searchsorted(ps,x,side='right'); return cumP[i-1]
bad=0; worst=0
for a8 in range(8*8,16*8):
    a=Q(a8,8)
    for w in (Q(1,8),Q(1,2),Q(1,1)):
        b=a+w
        true=S(math.exp(b))-S(math.exp(float(a)))   # primes in (e^a,e^b]
        err=harmonic_bin_error(a,b).hi/SCALE
        dev=abs(true-math.log(float(b/a)))
        worst=max(worst,dev/err)
        if dev>err: bad+=1; print('VIOLATION',a,b,dev,err)
print('harmonic bin bound: violations',bad,'max dev/err',worst)
# prime moment (2): P(e^t)/e^{2t}
bad=0; wl=0
for t8 in range(8*8,17*8):
    t=Q(t8,8); x=math.exp(float(t))
    v=Pm(x)/x**2
    lo=prime_moment_floor(t)/SCALE; hi=prime_moment_ceiling(t)/SCALE
    wl=max(wl,(v-lo)/(hi-lo))
    if not (lo<=v<=hi): bad+=1; print('moment violation',t,lo,v,hi)
print('prime moment (2): violations',bad,' (position of true value inside [lo,hi]; 0=lo,1=hi):max',wl)
# theta error
bad=0
cumth=np.cumsum(np.log(ps))
for t8 in range(8*8,17*8):
    t=Q(t8,8); x=math.exp(float(t)); i=np.searchsorted(ps,x,side='right')
    th=cumth[i-1]; e=theta_error(t).hi/SCALE
    if abs(th-x)>e: bad+=1
print('theta bound violations',bad)
