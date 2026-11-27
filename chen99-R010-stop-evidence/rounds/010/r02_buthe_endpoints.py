"""Replace coarse Dusart endpoint pi bounds by Büthe's finite li bounds, with integer series."""
from fractions import Fraction as Q
from math import isqrt
from functools import cache
from pathlib import Path
import csv
HERE=Path(__file__).resolve().parent
S=10**18;ceil=lambda a,b:-(-a//b)
# Directed fixed-point logarithms: 2 atanh((x-2^k)/(x+2^k)), ratio <=1/3.
def small(n,d):
    u=n*S//d;v=ceil(n*S,d);a=u*u//S;b=ceil(v*v,S)
    p,q=u,v;lo=hi=0
    for j in range(25):
        lo+=2*p//(2*j+1);hi+=ceil(2*q,2*j+1)
        p=p*a//S;q=ceil(q*b,S)
    hi+=ceil(9*q,4*51) # 2*(1-u_actual^2)^-1 <=9/4
    return lo,hi
l2,h2=small(1,3)
@cache
def logb(x):
    k=x.bit_length()-1;t=1<<k;l,h=small(x-t,x+t)
    return k*l2+l,k*h2+h
# E(u)=sum u^k/(k k!), k>=1.  All terms positive.  Here u<26.
# Fixed-point recurrence a_k=u^k/k!, directed at scale S.
@cache
def eis(x):
    u,v=logb(x);assert v<26*S
    p=q=S;lo=hi=0
    for k in range(1,101):
        p=p*u//(S*k);q=ceil(q*v,S*k)
        lo+=p//k;hi+=ceil(q,k)
    # all term ratios beyond k=100 <=26/101<1/3; bound omitted tail by 1.5 first term.
    q=ceil(q*v,S*101);hi+=ceil(3*q,2*101)
    return lo,hi
# Büthe finite Theorem 2 (1.9),(1.10), li(x)-pi(x) between zero and this cap.
def err(x):
    l=Q(logb(x)[0],S);r=isqrt(x)+1
    return Q(r,1)/l*(Q('1.95')+Q('3.9')/l+Q('19.5')/(l*l))
x0=1_000_000;pi0=78498;e0=err(x0);elo,ehi=eis(x0)
assert logb(x0)[0]>13*S and logb(x0)[0]*2>26*S
# li(x)-li(x0)=log(log x/log x0)+E(log x)-E(log x0).
# For our x>=x0, 0<=log ratio<1, no Euler gamma needed.
@cache
def pi_new(x):
    assert x>=x0 and x<=10**19
    el,eh=eis(x)
    low=pi0+Q(el-ehi,S)-err(x)
    high=pi0+Q(eh-elo,S)+1+e0
    # Combine with earlier elementary bounds if ever stronger.
    l,h=[Q(v,S) for v in logb(x)]
    lo_old=int(Q(x)/(h-1));lo_old=max(lo_old,int(Q(x)/h*(1+1/h+2/h**2)))
    up_old=int(Q(x)/(l-Q('1.1')))
    if x>2953652287:up_old=min(up_old,int(Q(x)/l*(1+1/l+Q('2.334')/l**2)))
    return max(lo_old,low.numerator//low.denominator),min(up_old,ceil(high.numerator,high.denominator))

def rows(h):
    file=HERE.parent/'009'/f'r02_moments_{h}.tsv'
    if h>=31:file=HERE/f'r02_marginal_{h}.tsv'
    if h==31:
        paths=[file,*sorted(HERE.glob('r02_tune31_*.tsv'))]
        tables=[[tuple(map(int,r.split()[:5])) for r in p.read_text().splitlines()] for p in paths]
        assert len(set(map(len,tables)))==1
        result=[]
        for group in zip(*tables):
            assert len({r[:2] for r in group})==1
            result.append((*group[0][:2],max(r[2] for r in group),max(r[3] for r in group),max(r[4] for r in group)))
        return result
    if h>=31:return [tuple(map(int,r.split()[:5])) for r in file.read_text().splitlines()]
    with file.open() as f:
        r=csv.reader(f,delimiter='\t');next(r);return [tuple(map(int,v[:5])) for v in r]
def integrate(rs,upper):
    total=0;old=0
    for l,r,v,pl,pr in rs:
        d=old-v
        ll,uu=(pl,pl) if pl>=0 else pi_new(l)
        total+=d*(uu if (d>=0)==upper else ll);old=v
    total+=old*(pr if pr>=0 else pi_new(r)[int(upper)])
    return total
if __name__=='__main__':
    newtriple=integrate(rows(1),True)
    oldtriple=10079503918050280-392327720112400-13515783
    M=newtriple+339580337735059+13515783
    print('triple upper',newtriple,'saved vs old triple',oldtriple-newtriple,'new M with latest full wheel four/five',M,flush=True)
    for h in (17,19,23,29,31,37,41,43,47):
        print('h, lower',h,integrate(rows(h),False),flush=True)
    print('pi endpoint cache',pi_new.cache_info())
