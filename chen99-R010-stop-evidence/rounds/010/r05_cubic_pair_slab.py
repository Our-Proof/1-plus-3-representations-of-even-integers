"""Uniform true cubic hit counts for any third prime, using only two real lists.
Original grid rectangle with analytic ordinary pi lower bound for the long c axis.
"""
from r05_cubic_true_conv import Shape,verify_toy
from bisect import bisect_left,bisect_right
from math import isqrt,prod
from pathlib import Path
import sys
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent/'009'))
from r02_energy_sum import pi
H=4*10**18-5001;z=5000

def grid(top,den):
    e=[z]
    while e[-1]<top:e.append(min(top,e[-1]+max(1,e[-1]//den)))
    return e
ma=1_587_401
while (ma+1)**3<=H:ma+=1
while ma**3>H:ma-=1
be=grid(isqrt(H//(z+1)),32);ce=grid(H//(z+1)**2,128)
ae=sorted(set(grid(ma,512)+[a for a in be if a<=ma]))
bl=be[bisect_left(be,50_000)];bh=be[bisect_right(be,100_000)-1]
ah=ae[bisect_right(ae,50_000)-1];cl=ce[bisect_left(ce,bh)];ch=ce[bisect_right(ce,H//(ah*bh))-1]
assert z<ah<=bl<bh<=cl<ch and ah*bh*ch<=H
assert bl>30000 and bh<904041 and cl>60184
flags=bytearray(b'\1')*(bh+1);flags[:2]=b'\0\0'
for p in range(2,isqrt(bh)+1):
    if flags[p]:flags[p*p::p]=b'\0'*((bh-p*p)//p+1)
a=[p for p in range(z+1,ah+1) if flags[p]];b=[p for p in range(bl+1,bh+1) if flags[p]]
C=pi(ch)[0]-pi(cl)[1];assert C>0
print('geometry',z,ah,bl,bh,cl,ch,'first two populations',len(a),len(b),'third population lower',C,flush=True)

def count(h):
    h=tuple(h);s=Shape(h+(3,));A=s.convolution(s.hist(a),s.hist(b));loss=[0]*s.n
    for r in (5,7,11,13):
        t=Shape(h+(3,r));X=t.convolution(t.hist(a),t.hist(b))
        assert t.n==s.n*(r-1)
        for j in range(s.n):
            v=[X[j+k*s.n] for k in range(r-1)];assert sum(v)==A[j]
            loss[j]+=max(v)
        del t,X
    lo=max(0,min(x-y for x,y in zip(A,loss)));return lo,lo*C

if __name__=='__main__':
    verify_toy();hs=[tuple(map(int,sys.argv[1:4]))] if len(sys.argv)==4 else [(17,19,23),(17,19,29)]
    total=0
    for h in hs:
        lo,v=count(h);print('h',prod(h),'pair lower for every third prime',lo,'true triple hit lower',v,flush=True);assert lo>0
        total+=v
    print('combined distinct conductor hit contributions',total,flush=True)
