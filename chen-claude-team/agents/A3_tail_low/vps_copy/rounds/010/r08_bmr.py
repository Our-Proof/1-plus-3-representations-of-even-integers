"""Independent rational two-term Bonferroni audit of the real weak masks."""
from fractions import Fraction as F
from itertools import combinations
from r08_first_drift import run,input_model,O,drift
import sys
def check(D):
    threshold=2*10**12
    rows=run(D,threshold)
    q=input_model()[0]
    weighted,unit=drift.costs(D,True,parts=True)
    ld=drift.logs(D)[0];lu=drift.logs(D+1)[1]
    outcomes=[]
    for first,d,(net,absent) in rows:
        active=[p for p in q if p not in absent]
        # Use true inverses and exact products, and the proved safe lower log.
        k=len(active)
        density=sum(F(1,p-1) for p in active)-sum(F(1,(p-1)*(r-1)) for p,r in combinations(active,2))
        err=F(k*(k+1),2*840)/ld
        logmass=max(0,(D*(density-err)).__floor__())
        fee=max(weighted-logmass*100//4285,unit-(logmass/lu).__floor__())
        if d>210:
            last=(O+D)//d*d
            local=drift.costs(last-O,True)
            fee=min(fee,local)
        outcomes.append((net-fee,absent,first))
    print('weak masks count and minimum above refined unrounded BMOR fees',len(rows),min(outcomes) if outcomes else None)
    print('global certified witness floor',min([threshold]+[row[0] for row in outcomes]))
    print('all borderline remainders',sorted(outcomes)[:12])
    return outcomes
if __name__=='__main__':check(int(sys.argv[1])//210*210)
