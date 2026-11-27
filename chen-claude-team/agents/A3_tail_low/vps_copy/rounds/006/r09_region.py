"""Outward budget for finite intervals using the L1 norm of the Selberg coefficients."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, isqrt, prod
from argparse import ArgumentParser
from r06_selberg import costs

S=10**16
def up(x): return F(ceil(S*x),S)
def down(x): return -up(-x)
@lru_cache(250000)
def trans(x,which):
    """Certified monotone interval: nearest decimal results moved by one ulp on each side."""
    x=F(x)
    with localcontext() as ctx:
        ctx.prec=48
        v=Decimal(x.numerator)/Decimal(x.denominator)
        l,r=v.next_minus(),v.next_plus()
        if which=='ln':l,r=l.ln(),r.ln()
        else:l,r=l.exp(),r.exp()
        return down(F(l.next_minus())),up(F(r.next_plus()))

def decimal_hi(x):
    with localcontext() as ctx:
        ctx.prec=48
        return Decimal(x.numerator)/Decimal(x.denominator)

def run(endpoint,params,grid=8192):
    L=F(endpoint); cap=F(2000)
    a,b,c=map(F,('.093','.317','.200'))
    t1,t2,ts,t3=map(F,params)
    delta=F('.001'); U=F('.74')
    eta0,eta1,etau=[F(x,1<<58) for x in [33467983575835,33133577174148,1451170582902130]]
    eps=F(47127,10**9); v=F(1,10**10)
    eglo,eghi=F('1.781072'),F('1.781073')
    primes=[p for p in range(3,2204,2) if all(p%i for i in range(2,isqrt(p)+1))]
    assert prod(primes)>1<<3073
    assert 3073*trans(F(2),'ln')[0]>2000
    assert prod(F(p-1,p-2) for p in primes)<F('10.404')
    assert F('10.404')*2*F(3,4)/eglo<9
    # The residual of the Euler product for C has log <=
    # sum_{n>=1001}2/[n(n-2)] = 1/999+1/1000.
    Cpartial=prod(1+F(2,p*(p-2)) for p in primes if p<=1000)
    assert Cpartial*trans(F(1,999)+F(1,1000),'exp')[1]<F('2.145')
    assert F('2.145')/2 + trans(F(-41),'exp')[1]/2<F('1.073')
    gain=F(126,100)/cap; price=F('.195')
    glog=lambda x: trans(x,'ln')[1]
    negexp=lambda x: trans(x,'exp')[1]
    loI=[F(0)]; hiI=[F(0)]
    for i in range(2*grid):
        x=3+F(i,grid); y=x+F(1,grid)
        loI.append(loI[-1]+down(trans(x-2,'ln')[0]/((x-1)*grid)))
        hiI.append(hiI[-1]+up(glog(y-2)/((y-1)*grid)))
    def FF(s):
        idx=max(0,ceil((s-3)*grid))
        return 2*eghi*(1+hiI[idx])/s
    s=t1/a; cor=F(0)
    for i in range(int((s-4)*grid)):
        cor+=down(loI[i]/(grid*(3+F(i+1,grid))))
    flo=2*eglo*(trans(s-1,'ln')[0]+cor)/s
    h=3*negexp(2-s)/s
    M0=(1+1/cap-F(1,10**10))*(1-v)/a*((1+eta0)*(flo-108*eps*h)-(eta0+eta1)*(2*eghi/3+106*eps*h))
    Y=F(0); W=F(0)
    Wmin=F('.085')
    def denom(x):
        w=(ts-x)/2
        excess=(w+5/L)*glog(w/a)-(w-a) if w>a else 0
        finite=(max(0,(ts-c)/2-a)+5/L)/(a*L)**2
        return w+gain-(1+F(1,10**12))*(excess+finite)
    for i in range(grid):
        d1=(c-a)/grid; x=a+i*d1; p=(t2-x-d1)/a
        Y+=up(d1/x*(FF(p)+106*eps*min(F(1),negexp(2-p))))
        d2=(b-c)/grid; x=c+i*d2
        G=denom(x+d2)
        assert G>Wmin
        W+=up(d2/x*eghi/G)
    M1=(1+1/L+4/L**2)/(2*(1-F(1,10**15)))*((1+etau)*(1+v)/a*(Y+2*(FF((t2-c)/a)+106*eps)/L**2)+W+2*eghi/(denom(b)*L**2))
    ell=glog(1+delta)
    def triple(x,y,diag):
        h=(y-x)/grid
        val=0
        for i in range(grid):
            s=x+i*h; edge=s if diag else b
            val+=up(h*glog((1-s-edge)/edge)/(s*(1-s)))
        return 2*eghi/(t3+2*gain)*(1+delta)*(1+4/L)*(val+2/L**2+(glog(y/x)+2/L**2)*(24*ell/L+8/L**2))
    M2=triple(a,b,False)/2; M3=triple(b,F(1,3),True)
    for t,k in [(t1,94),(t2,72)]:
        assert (F(1,2)-t)*L>glog(F(3,25))+(F(k,16)-1)*glog(F(1500000))
        assert t*L-glog(F(1500000))>500
    assert (F(1,2)-t3)*L >= 8*glog(L)
    A1,A2=705826855601605591342216499143,42903300784599412480693
    def suppressed(t):
        # Form L^3*exp(-dL) as a single quantity, avoiding a 1e-16 absolute
        # ceiling on an exponentially small factor before multiplication by A_i.
        return negexp(3*glog(L)+(t-F(1,2))*L+glog(F(A1 if t==t1 else A2,1500000)))
    AP=price/U*F('.041')*(suppressed(t1)+suppressed(t2)/2)
    # Odd multiples in the coefficient convolution give sum |lambda| <=1.073R/G.
    assert 9*F('1.073')**2*eghi**2<33 and min((ts-b)*L/2,(t3/2)*L)>100
    AP+=price*33/((Wmin*L)**2)*negexp(3*glog(L)+(ts-F(1,2))*L)*(glog(b/c)+2/L**2)/2
    original=costs(int(L))
    # With a=.093, b>=.314, L>=1750, delta=.001, the geometric ratio of
    # the two-region sum to r06's b=.304 grid-count bound is <= 8/L.
    assert (F(1,2)+negexp(-(b-a)*L/2))*ell < F(8)*(F(1,3)-F('.304')/2-a/2)*(1-F(S,isqrt(int((1+delta)*S**2))))
    rect=up(sum(F(str(q)) for i,q in enumerate(original) if i!=1)+F(str(original[1]))*8/L+F(1,10**12))
    net=M0-M1-M2-M3-AP-rect-F(1,10**6)
    print(endpoint,*params,'M0 M1 M2 M3 AP rect net',*[f'{float(x):.12f}' for x in [down(M0),up(M1),up(M2),up(M3),up(AP),rect,down(net)]],flush=True)
    assert net>0
if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('endpoint',type=int)
    parser.add_argument('params',nargs=4)
    parser.add_argument('--grid',type=int,default=8192)
    args=parser.parse_args()
    run(args.endpoint,args.params,args.grid)
