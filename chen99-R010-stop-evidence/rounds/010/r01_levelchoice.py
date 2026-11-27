"""Per q label choose a complete fixed Rosser weight, with all medium/AP costs."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'008'))
from r06_large_gap import profile
from r01_qsum import price
from decimal import Decimal as D,ROUND_CEILING
import r01_quickprice as Q
from r01_jointcost import endpoint_guard

def costs(S,S1,step,levels,C=D('.21')):
    a=D('.093');lo=a*S;hi=C*S
    v=endpoint_guard(S,D('1e-9'));center=(1+v)/(4*a)
    first=int(lo/step)+1;last=int((hi/step).to_integral_value(rounding=ROUND_CEILING))
    best=[D('Infinity')]*(last+1);chosen=[None]*(last+1)
    Q.joint.support_menus=Q.reverse.support_menus=Q.minimal
    try:
        for t in levels:
            G=profile(S,S1,a,t,step,True)
            A=Q.reverse.upper_table(S,S1,a,t,step,True,D('.269'),True,True,True,True,True,False,
                lambda B,m:Q.quote(S,S1,a,t,step,B,True,m))
            fixed=[D(0)]*(last+1)
            for j in range(first,last+1):
                fixed[j]=center*G[j]+A[j]+D('1e-25')
                if fixed[j]<best[j]:best[j]=fixed[j];chosen[j]=t
            print('level',t,price(fixed,a,C,S,step),flush=True)
        assert all(chosen[j] is not None for j in range(first,last+1))
        qmass=((C/a).ln()+D('.25')*lo*(-lo/2).exp())/(1-(-lo).exp())
        correction=price(best,a,C,S,step)
        print('choice correction',correction,'small q incl baseline',center*qmass+correction,
              'selected',[(t,chosen.count(t)) for t in levels],flush=True)
    finally:Q.joint.support_menus=Q.reverse.support_menus=Q.joint0

if __name__=='__main__':
    S,S1,step=map(D,sys.argv[1:4]);levels=list(map(D,sys.argv[4:]))
    Q.UNLIMITED=Q.KINK=Q.TWOWINDOWS=True
    costs(S,S1,step,levels)
