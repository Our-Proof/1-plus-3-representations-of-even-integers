"""Ordinary AP on a radius cell with a 1.05 upper prime-count line for a variable 1.05-or-larger explicit prime-count line."""
from decimal import Decimal as D
from itertools import combinations
from math import prod
def coefficient(S,R,w,v,a,subset=None):
    assert 200<=S<=R<=350 and a*S>=D('18.6') and 0<w<=v<2*a
    # The 350 log-N row covers Nx for every x<=143.
    def err(d):
        x=w*S-D(d).ln()
        if subset:
            return min(D(m)*(-(1-D(n)/b)*x).exp() for n,b,m in subset[1])
        return min(D(2486)*(-x/3).exp(),D(11020)*(-7*x/16).exp(),D(6182)*(-5*x/12).exp(),D(4147)*(-2*x/5).exp())
    l=a*S;pi=D('3.14159265358979323846264338327950288')
    pi_bound=max(D('1.05'),1+1/l+2/(l*(l-6))+(-l/2).exp()*(D('2.512')+l*l/(8*pi)+l/(4*pi))+D('1e-30'))
    log_y=(w-a)*S+(a/(pi_bound*w)).ln()
    lost=0
    if w>a and log_y>0:
        lost=max(0,(log_y+D('.27')-D('.27')*(-log_y).exp()-D('33.7')*(-log_y/3).exp())/(v*R))
    raw=(1+err(1)-lost)**2
    ps=(3,5,7);C={p:D(4)/(p*p*(p-1)) for p in ps}
    e={d:err(d) for d in (3,5,7,15,21,35)}
    worst=D(0)
    for mask in range(8):
        skip=[p for j,p in enumerate(ps) if (mask>>j)&1]
        free=[p for p in ps if p not in skip]
        best=raw
        for n in range(1,len(free)+1):
            for sub in combinations(free,n):
                val=raw-sum(C[p]*max(0,1-lost-e[p])**2 for p in sub)
                val+=sum(C[p]*C[q]*(1+e[p*q])**2 for p,q in combinations(sub,2))
                best=min(best,val)
        if subset:
            normalized=best*subset[0][tuple(skip)]
        else:
            normalized=best/prod((D(p-1)/(p-2) for p in skip),start=D(1))
        worst=max(worst,normalized)
    return worst+D('1e-34')
def required(low,high,ts,t,middle):
    from r04_450_bands import budget
    from r04_425 import cancelled_head,third_ratio
    return -budget(low,high,ts,t,'0',middle,bst='.326',cut='.21',net0='0',
                   gcd=cancelled_head,stratified=True,top_abel=third_ratio,cancel_ap=coefficient)
if __name__=='__main__':
    for l,r,ts,t,add in ((300,305,'.484','.430','.031731928'),(320,325,'.4845','.432','.003413065')):
        print('External cost <=',required(l,r,ts,t,add)+D('1e-14'))
