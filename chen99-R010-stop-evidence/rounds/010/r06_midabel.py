"""Integrate the uncoloured conductor large-sieve bound between odd primorial jumps."""
from decimal import Decimal as D,getcontext
from bisect import bisect_right
from functools import lru_cache
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'008'))
from r06_midconductors import odd_prime_logs,merged_profile,conductor_weight,prime_harmonic_error
from r06_outer import outer
getcontext().prec=50

def total(S,E,t,c0,c1,delta=D('.001'),b=D('.326'),a=D('.093'),outer_fn=None,merged_colours=False,jensen_colours=False,geometry=None):
    assert 200<=S<=E<=500 and 0<c0<c1<t<D('.5') and S/3>=72 and b*S>=72
    l,u=c0*S,c1*E
    ell=(1+delta).ln();gamma=(delta+(-b*S).exp()).sqrt()
    if outer_fn is None:outer_fn=lambda v:outer(v,True)
    @lru_cache(None)
    def price(start,end):
        # M grows at the primorial logs. The signed jump in -d(M/r) is favourable.
        logs=merged_profile(jensen_colours)[0] if merged_colours or jensen_colours else odd_prime_logs
        cuts=[start]+[v for v in logs if start<v<end]+[end]
        endweight=conductor_weight(end,merged_colours,jensen_colours)
        head=endweight*end.exp();cross=D(endweight);tail=endweight*(-end).exp()
        for x,y in zip(cuts,cuts[1:]):
            m=conductor_weight(x,merged_colours,jensen_colours)
            head+=m*(y.exp()-x.exp());cross+=m*(y-x);tail+=m*((-x).exp()-(-y).exp())
        return head,cross,tail
    cost=D(0)
    if geometry is not None:assert len(geometry)==2 and all(len(row)==3 and min(row)>=0 for row in geometry)
    for index,(weight,r,x,y) in enumerate(((D('.5'),(1-a)/2,a,b),(D(1),(1-b)/2,b,D(1)/3))):
        norm=((1+delta)/(1-2*(-S).exp())*(D('1.000001')*D('.335')*((y/x).ln()+prime_harmonic_error(S,x))).sqrt()
              *delta.sqrt()/(b*S))
        n=1+(r-b)*E/ell
        xs=(-(1-r)*S/2).exp()/(1-(-ell/2).exp())
        ys=(-b*S/2).exp()/(1-(-ell/2).exp())
        best=None
        for strips in range(1,16):
            value=D(0)
            for j in range(strips):
                start=l+(u-l)*j/strips;end=l+(u-l)*(j+1)/strips
                A,B,C=price(start,end)
                reg=n*(A*(-S/2).exp()+C*gamma)+B*(ys+xs*gamma)
                if geometry is not None:
                    G0,Gminus,Gplus=geometry[index]
                    reg=min(norm*reg,G0*(A*(-S/2).exp()+C*gamma)+B*(Gminus+Gplus*gamma))
                value+=outer_fn(t*E-start)*reg
            if best is None or value<best:best=value
        cost+=weight*best*(norm if geometry is None else 1)*(1+delta)*E**2/D('.74')
    return cost*(1+D('1e-28'))+D('1e-28')

if __name__=='__main__':
    from sys import argv
    print(total(*map(D,argv[1:])))
