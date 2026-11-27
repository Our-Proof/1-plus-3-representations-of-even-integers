"""Audit the translation endpoints, all previously unavailable masks and prime pairs."""
import argparse
import json
from decimal import Decimal as Z, getcontext, ROUND_CEILING
from itertools import combinations
from math import prod, isqrt
from pathlib import Path
from runpy import run_path

getcontext().prec = 65
HERE = Path(__file__).resolve().parent
A, B = 4*10**18, 401*10**16
BASE, LIMIT = B//210*210, 469793440547
ORIGINAL = 4010013693512568210
class I:
    def __init__(self, a, b=None):
        self.a = Z(a)
        self.b = self.a if b is None else Z(b)
    @staticmethod
    def bounds(lo, hi):
        return I(lo.next_minus(),hi.next_plus())
    def __add__(s,t):
        t=interval(t)
        return I.bounds(s.a+t.a,s.b+t.b)
    __radd__=__add__
    def __sub__(s,t):
        t=interval(t)
        return I.bounds(s.a-t.b,s.b-t.a)
    def __rsub__(s,t):return interval(t)-s
    def __mul__(s,t):
        t=interval(t)
        vals=[x*y for x in (s.a,s.b) for y in (t.a,t.b)]
        return I.bounds(min(vals),max(vals))
    __rmul__=__mul__
    def __truediv__(s,t):
        t=interval(t)
        assert t.a*t.b>0
        vals=[x/y for x in (s.a,s.b) for y in (t.a,t.b)]
        return I.bounds(min(vals),max(vals))
    def __rtruediv__(s,t):return interval(t)/s
    def log(s):return I.bounds(s.a.ln(),s.b.ln())
    def sqrt(s):return I.bounds(s.a.sqrt(),s.b.sqrt())
    def ceil(s):
        l=int(s.a.to_integral_value(rounding=ROUND_CEILING))
        assert l==int(s.b.to_integral_value(rounding=ROUND_CEILING))
        return l
def interval(x):return x if isinstance(x,I) else I(x)
def gamma_bound():
    h=sum(1/I(j) for j in range(1,1001))
    return I((h-I(1001).log()).a,(h-I(1000).log()).b)
GAMMA=gamma_bound()
def li(x):
    u=x.log()
    total=GAMMA+u.log()
    b=I(1)
    for k in range(1,161):
        b=b*u/k
        total=total+b/k
    tail=b*u/(161*161)/(1-u/162)
    return I(total.a,(total+tail).b)
def costs(d, improved, rough=False):
    d=I(d)
    x=I(BASE-2)
    l,y,w,h=d.log(),x.log(),(2*d).log(),I(2).log()
    a=I('1.1')
    head=d-d.sqrt()/20 if improved else d*l/(l-a)-(d-10**6)/(l-1)
    weighted=(head - d*h/(l-1)+d.sqrt()+4*d*h/l
              +d*x/((x-d)*(y-a))+d*((((y-a)/(w-a)).log())+h/(w-a)))/I('42.84')
    unit=li(d+1) if improved else (d+1)/((d+1).log()-a)
    if rough:
        excluded=d/52-d/(160*l)
        weighted=weighted-excluded/I('42.84')
        unit=unit-excluded/(d+1).log()
    return weighted,unit
def products(primes):
    return sorted(prod(t) for i in range(len(primes)+1) for t in combinations(primes,i))
def new_masks(end):
    ps=[n for n in range(11,90) if all(n%p for p in range(2,isqrt(n)+1))]
    left,right=products(ps[:10]),products(ps[10:])
    points={}
    for p in left:
        for q in right:
            m=210*p*q
            if m>end:break
            if B//m==(A-1)//m:
                for n in range((B//m+1)*m,end+1,m):
                    points.setdefault(n,[]).append(m)
    return points
def search(rough=False):
    lo,hi=10**12//210,10**14//210
    while hi-lo>1:
        k=(lo+hi)//2
        if max(v.b for v in costs(210*k,True,rough))<=LIMIT-1:lo=k
        else:hi=k
    return BASE+210*lo
def main():
    improved=4010013724201133460
    parser=argparse.ArgumentParser()
    parser.add_argument('--search',action='store_true')
    opt=parser.parse_args()
    stronger=4010013990271967370
    if opt.search:
        assert (search(),search(True))==(improved,stronger)
    cert=json.loads((HERE/'r08-move-log.json').read_text())
    pairs=dict(cert['pairs'])
    assert len(pairs)==len(cert['pairs'])
    verify=run_path(str(HERE.parent/'001/r09_verify.py'))['verify_prime_table']
    verify(cert['lucas'],[v for n,q in pairs.items() for v in (q,n-q)])
    for typ,rough,end in [(False,False,ORIGINAL),(True,False,improved),(True,True,stronger)]:
        print('improved',typ,'rough',rough,'end',end,'new', (end-BASE)//210,'full',end//210-(A-1)//210)
        for n in (end-210,end,end+210):
            w,u=costs(n-BASE,typ,rough)
            print(n,'weighted',w.ceil(),'unit',u.ceil(),'margin',LIMIT-max(w.ceil(),u.ceil()))
        pts=new_masks(end)
        print('masks',len(pts),'multiplicity',sum(map(len,pts.values())), 'first,last',min(pts),max(pts),
              'new missing prime pairs',sorted(pts.keys()-pairs.keys()))
        assert not pairs.keys()-pts.keys()
        if rough:
            extended=json.loads((HERE/'r09-move34.json').read_text())
            new_pairs=dict(extended['pairs'])
            assert len(new_pairs)==len(extended['pairs'])==len(pts)
            assert extended['end']==end and new_pairs.keys()==pts.keys()
            verify(extended['lucas'],[v for n,q in new_pairs.items() for v in (q,n-q)])
            print('verified extended prime pairs',len(new_pairs),'nodes',len(extended['lucas']))
        else: assert pts.keys()==pairs.keys()
    print('Prime certificates',len(cert['lucas']))
if __name__=='__main__':main()
