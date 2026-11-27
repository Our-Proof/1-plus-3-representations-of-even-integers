"""Allow unknown auxiliary divisors of N via the exact ideal-density deletion formula."""
from fractions import Fraction as F
from math import ceil
import json
import heapq
from r02_radii import make
from r02_budget import here,rows
from r02_energy_sum import integrate
def audit(R):
    M=integrate(rows(1),True)+392327720112400+13515783
    lower=4713779345902904;scale=10**15
    table=json.loads((here/f'r02_radius{R}.json').read_text())
    delta=lower-R-ceil(F(M*table['main'][1],scale))
    fees={}
    for h in (17,19,23,29):
        hit=integrate(rows(h));g=table['gamma'][str(h)][0]
        fees[h]=ceil(F(-g*h,scale)*(F(M,h-1)-hit))
    net=delta-sum(fees.values())
    single,pair=make(R,True);qs=sorted(single)
    individual={q:net-(M*single[q]+scale-1)//scale+fees.get(q,0) for q in qs}
    passed=[q for q,v in individual.items() if v>0]
    decoded=[(k//5001,k%5001,v) for k,v in pair.items() if v>0]
    def cap(p0):
        ps=[q for q in qs if q>=p0];n=0;prod=1
        for q in ps:
            if prod*q>4010000000000000000//2:break
            prod*=q;n+=1
        a=sum(heapq.nlargest(n,(max(0,single[q]) for q in ps)))
        b=sum(heapq.nlargest(n*(n-1)//2,(v for r,s,v in decoded if r>=p0)))
        return n,a,b,net-ceil(F(M*(a+b),scale))
    safe=[q for q in qs if q*q>R]
    left=0;right=len(safe)-1
    while left<right:
        mid=(left+right)//2
        if cap(safe[mid])[-1]>0:right=mid
        else:left=mid+1
    p=safe[left]; c=cap(p);prev=(safe[left-1],cap(safe[left-1])) if left else None
    out={'R':R,'net_without_divisors':net,'first_uniform_prime':p,'uniform':c,'previous':prev,
         'singleton_passes':len(passed),'singleton_fails':[q for q in qs if q not in passed],
         'common_checkpoints':{str(q):cap(q) for q in (149,251,503,1009,2003,3001,4001) if q*q>R}}
    (here/f'r02_dividing{R}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(R,'earliest allowed prime, [maximum number, single correction, pair correction, remaining]:',p,c,'singleton fails',out['singleton_fails'],flush=True)
if __name__=='__main__':
    import sys
    for r in (list(map(int,sys.argv[1:])) or [10000,20000]):audit(r)
