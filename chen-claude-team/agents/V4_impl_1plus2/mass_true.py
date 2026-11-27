import sys, math, time
sys.dont_write_bytecode=True
import numpy as np
from scipy.integrate import quad
a=42.83; b=43.0; L=a
z=65/16; y=243/16
def W(x):
    return x*(1-x)*(1-(1/b)*sum(x**j/j for j in range(1,5)))
def g(lq,lr):
    lU=L-lq-lr
    x0=math.exp(lr-lU)   # r/U
    if x0>=1: return 0.0
    f=lambda x: W(x)/(lU+math.log(x))
    return quad(f,x0,1,limit=100,epsabs=1e-14,epsrel=1e-10)[0]
def G(lq):
    hi=(L-lq)/2
    if hi<=y: return 0.0
    return quad(lambda lr: g(lq,lr)/lr,y,hi,limit=200,epsrel=1e-9)[0]
# exact primes q in (e^z, e^y]
LIM=4_300_000
sv=bytearray([1])*(LIM+1); sv[0]=sv[1]=0
for i in range(2,int(LIM**.5)+1):
    if sv[i]: sv[i*i::i]=bytearray(len(sv[i*i::i]))
ps=[p for p in range(3,LIM+1) if sv[p] and math.exp(z)<p<=math.exp(y)]
grid=np.linspace(z,y,200)
Gv=np.array([G(t) for t in grid])
from scipy.interpolate import CubicSpline
cs=CubicSpline(grid,Gv)
one=sum(cs(math.log(p))/p for p in ps)
# zero-medium: q in (y, (L)/3), r>q
def Z():
    def inner(lq):
        hi=(L-lq)/2
        if hi<=lq: return 0.0
        return quad(lambda lr: g(lq,lr)/lr,lq,hi,limit=200,epsrel=1e-9)[0]/lq
    return quad(inner,y,L/3,limit=200,epsrel=1e-8)[0]
zero=Z()
print('one-medium sum_q (1/q)G =',one,' zero-medium=',zero)
print('main true centre (units X, incl 6b) =',6*b*(zero+0.5*one))
print('  of which zero part',6*b*zero,' one part',6*b*0.5*one)
