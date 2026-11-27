"""Integrate certified middle-factor lower rows using both endpoint prime bounds."""
from functools import cache
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import json
import sys
from r02_largec import log_bounds
from r02_gamma import gamma17

@cache
def pi(x):
    assert x>60184
    lo,hi=log_bounds(x)
    lower=int(x/(hi-1));upper=int(x/(lo-F(11,10)))
    if x>88783:lower=max(lower,int(F(x)/hi*(1+1/hi+2/hi**2)))
    if x>2953652287:upper=min(upper,int(F(x)/lo*(1+1/lo+F(2334,1000)/lo**2)))
    return lower,upper

def integrate(rows,upper=False):
    total=0;old=0
    for l,r,w,pl,pr,*_ in rows:
        diff=old-w
        ll,uu=(pl,pl) if pl>=0 else pi(l)
        total+=diff*(uu if (diff>=0)==upper else ll)
        old=w
    total+=old*(pr if pr>=0 else pi(r)[int(upper)])
    return total

def summarize(files):
    data=[json.loads(Path(p).read_text()) for p in files];h=data[0]['h'];per=h-1
    rows=[r[:] for r in data[0]['rows']]
    for raw in data[1:]:
        assert h==raw['h']
        for row,other in zip(rows,raw['rows']):
            assert row[:2]==other[:2];row[2]=max(row[2],other[2])
    available=integrate(rows)
    unit=F(-gamma17(h)[0],10**15)
    cost=ceil(unit*h*(F(10229622480749400,per)-available))
    print(h,[v['db'] for v in data],available,cost)
    return available,cost
if __name__=='__main__':summarize(sys.argv[1:])
