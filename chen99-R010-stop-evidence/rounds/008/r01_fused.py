"""Jointly price the whole low-q upper sieve and select its level per q box."""
from decimal import Decimal as D,getcontext
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sys
from r01_reverse import upper_table,up
from r01_jointcost import endpoint_guard
from r01_adaptive import EPS
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'005'))
from r03_higher import high
getcontext().prec=55

def kernel(t,lo,hi,S,a,monotone=False):
    slo=(t-hi/S)/a
    shi=(t-lo/S)/a
    if slo<=2: tail=D(1)
    elif slo<=3:tail=(2-slo).exp()
    else:tail=3*(2-slo).exp()/slo
    return high(Q(slo),Q(slo if monotone else shi))+106*EPS*tail+D('1e-25')

def costs(S,S1,a,step,cuts,levels,tri=True,apconst=D('.269'),nsub=8,monotone=False,local=False,dense=False,wide=False,signed=False,bonf=False,poly=False):
    q0=a*S
    profiles={t:upper_table(S,S1,a,t,step,tri,apconst,local,dense,wide,signed,bonf,poly) for t in levels}
    rho=D('.5') if tri else D(1)
    # The exact positive center supplies rho(1+v)/(2a); allow v=1e-8 here.
    guard=endpoint_guard(S,D('1e-8'))
    primary=rho*(1+guard)/(2*a)
    harm=min(2/S**2,2*q0*(-q0/2).exp())+D('1e-28')
    scale=1/(1-(-q0).exp())
    @lru_cache(None)
    def cell(j,lo,hi):
        mass=((hi/lo).ln()+harm)*scale+D('1e-27')
        charges={t:profiles[t][j]*mass for t in levels}
        width=(hi-lo)/nsub
        for i in range(nsub):
            x=lo+i*width;y=x+width
            qm=((y/x).ln()+(0 if monotone else harm))*scale+D('1e-27')
            for t in levels:
                charges[t]+=primary*qm*kernel(t,x,y,S,a,monotone)
        if monotone:
            for t in levels:
                charges[t]+=primary*harm*scale*kernel(t,hi,hi,S,a,True)
        return charges

    for cutoff in cuts:
        sums={t:D(0) for t in levels}; minimum=D(0); ranges=[]
        q1=cutoff*S
        for j in range(int(q0/step)+1,up(q1/step)+1):
            lo=max(q0,(j-1)*step);hi=min(q1,j*step)
            if hi<=lo:continue
            charges=cell(j,lo,hi)
            for t in levels:sums[t]+=charges[t]
            best=min(levels,key=charges.__getitem__)
            minimum+=charges[best]
            if not ranges or ranges[-1][1]!=best:ranges.append((lo/S,best))
        yield cutoff,sums,minimum+D('1e-20'),ranges

if __name__=='__main__':
    from argparse import ArgumentParser
    p=ArgumentParser()
    p.add_argument('S',type=D);p.add_argument('S1',type=D)
    p.add_argument('--levels',nargs='+',type=D,default=list(map(D,('.474','.480','.484','.488','.492'))))
    p.add_argument('--cuts',nargs='+',type=D,default=list(map(D,('.19','.20','.205','.21','.22'))))
    p.add_argument('--step',type=D,default=D('.35'))
    p.add_argument('--a',type=D,default=D('.093'))
    p.add_argument('--K',type=D,default=D('.269'))
    p.add_argument('--monotone',action='store_true')
    p.add_argument('--local',action='store_true')
    p.add_argument('--dense',action='store_true')
    p.add_argument('--wide',action='store_true')
    p.add_argument('--signed',action='store_true')
    p.add_argument('--bonf',action='store_true')
    p.add_argument('--poly',action='store_true')
    a=p.parse_args()
    for cut,fix,mix,regions in costs(a.S,a.S1,a.a,a.step,a.cuts,a.levels,apconst=a.K,monotone=a.monotone,local=a.local,dense=a.dense,wide=a.wide,signed=a.signed,bonf=a.bonf,poly=a.poly):
        print('c',cut,'best fixed',min(fix.values()),'joint',mix,flush=True)
        print('fixed',[(str(t),str(v)) for t,v in fix.items()],'level intervals',regions,flush=True)
