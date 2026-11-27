"""Trade auxiliary-prime prefix size against required genuine cubic total."""
from fractions import Fraction as F
from math import isqrt,comb,prod
B=4010000000000000000;M=10079503918050280;L=4755384658808120-20000
P=[p for p in range(17,5001) if all(p%q for q in range(2,isqrt(p)+1))]
S=10**120;T=10**20
assert prod(P[:11])*P[12]>B and B//prod(P[:12])+1==2

def cdiv(a,b):return -(-a//b)
def fourth(n):return isqrt(isqrt(n))
def rankin(ps):
    ans=[10**200]*13
    for i in range(4,17):
        m,r=divmod(i,4);e=[S]+[0]*12
        for p in ps:
            lo=fourth(p**r*T**4) if r else T
            w=cdiv(S*T,p**m*lo)
            for k in range(12,0,-1):e[k]+=cdiv(e[k-1]*w,S)
        hi=fourth(B**r*T**4)+1 if r else T
        for k in range(8,13):ans[k]=min(ans[k],cdiv(2*B**m*hi*e[k],T*S))
    ans[12]=2 # product cutoff forces smallest 12 only
    return ans

def poly(r,D,k):return F((k-r)*(k-r-1),r*(r+1))*(1-F(k,D))

def moments(ps):
    x=[F(1,p-1) for p in ps];H=sum(x);Q=sum(y*y for y in x)
    return H,(H*H-Q)/2,(H**3-3*H*Q+2*sum(y**3 for y in x))/6

def run():
    for Y in (499,701,877,997,1499,1999,2999,3999,5000):
        ps=[p for p in P if p<=Y];H,e2,e3=moments(ps);high=rankin(ps)
        opts=[]
        for r in (1,2):
            for D in range(7,13):
                vals=[poly(r,D,k) for k in range(4)];co=[]
                while vals:co.append(vals[0]);vals=[b-a for a,b in zip(vals,vals[1:])]
                eta=max((max(0,-poly(r,D,k))/comb(k,D+1) for k in range(D+1,13)),default=F(0))
                extra=eta*high[D+1] if D<12 else F(0)
                low=M*(1+co[1]*H+co[2]*e2)+extra
                ratio=(low-L)/(-co[3]*M*e3);margin=L-(low+co[3]*M*e3)
                opts.append((ratio,r,D,margin))
        a=min(opts);b=max(opts,key=lambda t:t[-1]);print('Y,count',Y,len(ps),'least ratio',float(a[0]),'r,D',a[1:3],'margin if ideal',int(a[3]),'best margin',int(b[3]),'r,D',b[1:3],flush=True)
if __name__=='__main__':run()
