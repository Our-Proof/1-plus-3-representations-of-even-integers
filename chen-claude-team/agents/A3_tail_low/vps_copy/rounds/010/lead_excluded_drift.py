"""Mask-specific monotone weighted and unweighted shift costs for the 4.06 window."""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil
import argparse
from r08_first_drift import O,input_model
from r08_drift_exact import logs
from itertools import combinations
from pathlib import Path
import json

# A unit-class theta error < y/(840 log y) holds for all single and pair moduli used.
SCALE=10**12
THRESHOLD=8*10**9
FOUR=22479422533


def potential(d):
    y=d+1
    ld=logs(y)[0]
    assert y>THRESHOLD*100 and ld>35
    cost_w=(y+d*(1+logs(F(O-2,d))[1])/ld)/F('42.84')
    # Partial summation for pi at THRESHOLD, and two upper rectangles for the integral.
    # theta_allowed(t) uses log(t)>22 throughout that integral.
    cost_p=y/ld
    integral=F(y,100*22**2)+y/logs(F(y,100))[0]**2
    return tuple(ceil(v) for v in (cost_w,cost_p,integral))


def replay(d, patch=None):
    q,pair,base,singles,other,growth,root=input_model()
    assert max(q)**2<10000
    w,prime,integral=potential(d)
    # Weight in units of SCALE. Round upper and lower Bonferroni terms separately.
    one=[SCALE//(p-1) for p in q]
    two=[[ceil(F(SCALE,(p-1)*(r-1))) for r in q] for p in q]
    exclude=[[0]*len(q) for _ in q]
    for i,j in combinations(range(len(q)),2):
        exclude[i][j]=exclude[j][i]=two[i][j]
    # Effective alpha = one minus the sum of one-class masses plus all pair masses.
    origin=SCALE-sum(one)+sum(two[i][j] for i,j in combinations(range(len(q)),2))
    marginal=[one[i]-sum(row) for i,row in enumerate(exclude)]
    assert len(q)==20
    @lru_cache(None)
    def errors(n):
        terms=n*(n+1)//2
        return ceil(F(terms*SCALE,840*35)),ceil(F(terms*SCALE,840*22))
    upper=O+d
    masks=0; weak=0; weak_hits=0
    least_positive=None
    first_weak=None
    weak_points=set()
    def visit(j,indices,mask,divisor,cap,lower,alpha):
        nonlocal masks,weak,weak_hits,least_positive,first_weak
        first=(O//divisor+1)*divisor
        if first>upper:
            return
        masks+=1
        best=max([lower]+[v for m,v in other if m&mask==m])
        charge=best-(cap+999999)//10**6-FOUR
        e35,e22=errors(len(q)-len(indices))
        a=alpha+e35
        # Divide only after summing the two pi terms.
        spent=max((a*w+SCALE-1)//SCALE,
                  THRESHOLD+(a*prime+(alpha+e22)*integral+SCALE-1)//SCALE)
        slack=charge-spent
        if slack<=0:
            weak+=1;weak_hits+=(upper-first)//divisor+1
            if patch is not None:
                assert (upper-first)//divisor<1000
                weak_points.update(range(first,upper+1,divisor))
            if first_weak is None or first<first_weak[0]:
                first_weak=(first,tuple(q[i] for i in indices),slack)
        elif least_positive is None or slack<least_positive[0]:
            least_positive=(slack,tuple(q[i] for i in indices),spent)
        for i in range(j,len(q)):
            new=divisor*q[i]
            if new>upper:
                break
            v=cap+growth[i]+sum(pair[i][k] for k in indices)
            b=alpha+marginal[i]+sum(two[i][k] for k in indices)
            visit(i+1,indices+(i,),mask|1<<i,new,v,max(lower,singles[i]),b)
    visit(0,(),0,210,base,root,origin)
    print('last, targets, masks, worst positive (net, factors, cost), weak masks, weak hits, first weak',
          upper,d//210,masks,least_positive,weak,weak_hits,first_weak,flush=True)
    if patch is not None:
        from lead_402_patch import certify_primes
        data=json.loads(Path(patch).read_text())
        assert [n for n,_ in data['pairs']]==sorted(weak_points)
        primes=certify_primes(data['lucas'])
        assert all(p in primes and n-p in primes for n,p in data['pairs'])
        print('Verified',len(weak_points),'exceptional targets using',len(primes),'prime nodes.')
    return least_positive,weak


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('radius',type=int,nargs='?',default=2600000000000000)
    parser.add_argument('--patch')
    args=parser.parse_args()
    replay(args.radius//210*210,args.patch)
