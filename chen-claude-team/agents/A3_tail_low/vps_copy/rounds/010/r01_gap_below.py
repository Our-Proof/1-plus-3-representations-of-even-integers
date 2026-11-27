"""Fixed large Rosser gap with variable ordinary Mertens-product guard."""
from decimal import Decimal as D
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'008'))
from r06_large_gap import profile
from r01_jointcost import endpoint_guard
from r01_qsum import price

def gross(S,S1,step):
    a,c=D('.093'),D('.21');z=a*S
    # The existing Abel certificate is valid for this range.
    assert z>=D('24.4').ln()
    v=endpoint_guard(S,D('1e-9'))
    q=price(profile(S,S1,a,D('.492'),step,True),a,c,S,step)
    low=profile(S,S1,a,D('.496'),step,False)[0]
    qmass=((c/a).ln()+D('.25')*z*(-z/2).exp())/(1-(-z).exp())
    margin=((1-2*(-S).exp())*(1-v)*(1-low)/2-(1+v)*(q+qmass)/4)/a
    return q,low,v,margin-D('1e-25')

if __name__=='__main__':
    S,S1,step=map(D,sys.argv[1:4])
    print(S,S1,*gross(S,S1,step),flush=True)
