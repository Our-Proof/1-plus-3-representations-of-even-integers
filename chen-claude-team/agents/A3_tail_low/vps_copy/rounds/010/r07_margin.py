"""Outward costs and the empty-mask break-even radius for the 4.06 wheel."""
from decimal import ROUND_CEILING
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod
from r08_first_drift import O,input_model
from r07_shift_check import c
from r09_move_check import I,li
Q,PAIRS,BASE,LOW,OTHERS,GROW,ROOT=input_model()
MARGIN=ROOT-(BASE+999999)//10**6-22479422533
LI2=li(I(2))
EXTRAS=(97,101,103,107,109)

def rational(q):
    return I(q.numerator)/q.denominator
@lru_cache(None)
def constants(good,star):
    a=F(1);e=F(0)
    for k in (1,2):
        for ps in combinations(good,k):
            a+=(-1)**k * F(1,prod(p-1 for p in ps))
            e+=c(prod(ps))
    if star and len(good)>=3:
        hub=good[0]
        for p,q in combinations(good[1:],2):
            mod=hub*p*q
            rho=F(1,(hub-1)*(p-1)*(q-1))
            if mod<=100000 and rho>c(mod)/35:
                a-=rho;e+=c(mod)
    return rational(a),rational(e)
@lru_cache(None)
def common(d):
    y=I(d+1);d0=I(d);l=y.log()
    assert d+1>=8*10**9
    w=(y+d0*(I(O-2).log()/l).log()+d0/l)/I('42.84')
    return w,l,li(y),y/(l*l)
def costs(d,good,star=True):
    a,e=constants(tuple(good),star)
    w,l,liy,error=common(d)
    return (a+e/l)*w, a*liy+(1-a)*LI2+e*error
def bounds(cost):
    return tuple((int(x.a.to_integral_value(rounding=ROUND_CEILING)),
                  int(x.b.to_integral_value(rounding=ROUND_CEILING))) for x in cost)
def run():
    assert MARGIN==42135096074829
    for name,good,star in [('all 20',Q,False),('20 with pivot 11',Q,True),('23 nondivisors',Q+list(EXTRAS[:3]),True),('25 nondivisors',Q+list(EXTRAS),True)]:
        lo=26*10**14//210;hi=31*10**14//210
        assert max(x.b for x in costs(210*lo,good,star))<=MARGIN-1
        assert max(x.a for x in costs(210*hi,good,star))>MARGIN-1
        while hi-lo>1:
            m=(lo+hi)//2
            if max(x.b for x in costs(m*210,good,star))<=MARGIN-1:lo=m
            else:hi=m
        last=bounds(costs(210*lo,good,star));nxt=bounds(costs(210*hi,good,star))
        assert max(u for _,u in last)<MARGIN<=max(l for l,_ in nxt)
        print(name,'last radius and costs',210*lo,last,'next',210*hi,nxt)
    d=262*10**13//210*210
    print('base 2.62e15',d,O+d,bounds(costs(d,Q)),MARGIN)
if __name__=='__main__':run()
