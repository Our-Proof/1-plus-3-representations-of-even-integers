"""Independent CRT/Abel charge for a mask, with optional anchored triple refund."""
import sys
from fractions import Fraction as F
from math import prod,ceil,lcm
from itertools import combinations
from functools import lru_cache
from r08_first_drift import input_model,O
from r08_drift_exact import logs
Q,P,U,L,others,growth,root=input_model()
D=(int(sys.argv[1]) if len(sys.argv)>1 else 2620000000000000)//210*210
USE_STAR='--original' not in sys.argv
Y=D+1
S=10**12
TH=8*10**9
ld,ud=logs(Y)
w=ceil((Y+D*(1+logs(F(O-2,D))[1])/ld)/F('42.84'))
ip=ceil(Y/ld)
ii=ceil(F(Y,100*22**2)+Y/logs(F(Y,100))[0]**2)
def eps(up):return (up.numerator+up.denominator-1)//up.denominator
common=lcm(*(p-1 for p in Q))**3*840*160*35*22
one={p:common//(p-1) for p in Q}
two={(p,r):common//((p-1)*(r-1)) for p,r in combinations(Q,2)}
trs={lg:{(l,p,r):max(0,common//((l-1)*(p-1)*(r-1))-common//((840 if l*p*r<=10000 else 160)*lg)) for l,p,r in combinations(Q,3) if l*p*r<=100000} for lg in (35,22)}
@lru_cache(None)
def mass(active,lg):
    # CRT reciprocals used as exact rationals, rounded only once after all terms.
    pairs=list(combinations(active,2))
    alpha=common-sum(one[p] for p in active)+sum(two[p,r] for p,r in pairs)
    v=alpha+(len(active)*(len(active)+1)//2)*(common//(840*lg))
    if USE_STAR and len(active)>=3:
        ell=active[0]
        refund=sum(trs[lg].get((ell,p,r),0) for p,r in combinations(active[1:],2))
        v-=refund
    return (S*v+common-1)//common
def fee(indices):
    active=tuple(p for i,p in enumerate(Q) if i not in indices)
    c35,c22=mass(active,35),mass(active,22)
    return max((c35*w+S-1)//S,TH+(c35*ip+c22*ii+S-1)//S)
upper=O+D
plain=max(2*w,TH+2*(ip+ii))
record=[]; tested=0; worst=10**30
def search(j,Fidx,flags,div,cap,lower):
    global tested,worst
    first=(O//div+1)*div
    if first>upper:return
    best=max([lower]+[v for flag,v in others if flag&flags==flag])
    charge=best-(cap+999999)//1000000-22479422533
    if charge<=plain:
        tested+=1
        spend=fee(Fidx)
        slack=charge-spend;worst=min(worst,slack)
        if slack<10**12:record.append((slack,first,div,tuple(Q[i] for i in Fidx),charge,spend))
    for k in range(j,len(Q)):
        if div*Q[k]>upper:break
        search(k+1,Fidx+(k,),flags|1<<k,div*Q[k],cap+growth[k]+sum(P[k][l] for l in Fidx),max(lower,L[k]))
if __name__=='__main__':
    search(0,(),0,210,U,root)
    print('radius, end, tested low nets, worst',D,upper,tested,worst,flush=True)
    for row in sorted(record)[:12]:print(row)
