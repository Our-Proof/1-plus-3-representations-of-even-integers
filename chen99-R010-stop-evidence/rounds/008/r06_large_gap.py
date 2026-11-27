"""Upper enclosure for the finite large-prime Rosser first-failure mass."""
from decimal import Decimal as D, getcontext, ROUND_CEILING
from functools import lru_cache
from argparse import ArgumentParser

getcontext().prec=50
PREC, LANE=55,144
UNIT=1<<PREC
BASE=1<<LANE
EPS=D('.000047127')
T=D(1500000)
TINY=D('1e-37')

def cup(x):
    return int(x.to_integral_value(rounding=ROUND_CEILING))

def profile(S,S1,a,t,step,upper):
    floor=T.ln()*S/S1-TINY
    z=a*S
    dlog=t*S
    assert t>2*a and floor>10
    qmin=z if upper else D(0)
    degree=int((dlog-qmin)/floor)+2
    lanes=cup(dlog/step)+degree+6
    ones=((1<<(LANE*lanes))-1)//(BASE-1)
    rounding=ones*(UNIT-1)
    result_mask=ones*((1<<84)-1)
    bound_mask=ones*((1<<(84+PREC))-1)
    states=[0]*(degree+1)
    for k in range(int(floor/step)+1,cup(z/step)+1):
        lo=max(floor,(k-1)*step); hi=min(z,k*step)
        if hi<=lo:continue
        eps=EPS
        for threshold,loc in ((5000000,'.000024261'),(3500000,'.000033310'),(2000000,'.000042861')):
            if lo>D(threshold).ln()+TINY:
                eps=D(loc)
                break
        mass=(hi/lo).ln()+(1+eps).ln()
        if lo>=22:
            err=lambda v:D('.12')*v*(-v/2).exp()
            mass=min(mass,((hi/lo).ln()+err(lo)+err(hi))/(1-(-lo).exp()))
        im=cup((mass+TINY)*UNIT)
        inv=cup(((1+EPS)*z/lo+TINY)*UNIT)
        upper_cut=cup((dlog-3*lo+TINY)/step)
        lower_fail=cup((dlog-3*hi-TINY)/step)
        @lru_cache(None)
        def mask(n):
            return (1<<(LANE*max(0,min(lanes,n))))-1
        nxt=[w<<PREC for w in states]; c=UNIT
        for j in range(1,degree+1):
            c=(c*im+j*UNIT-1)//(j*UNIT)
            for n in range(degree-j+1):
                # B is the sum of upward-rounded tags, including q for the upper layer.
                def pass_end(last):
                    return lanes if last<=0 else upper_cut+n+int(upper)-(last-1)*(k-1)
                checked=(n+j)%2==int(upper)
                top=pass_end(j if checked else j-1)
                shifted=(states[n+j]>>(LANE*j*k))&mask(top)
                nxt[n]+=c*shifted
                if checked:
                    min_B=lower_fail-(j-1)*k
                    possible=mask(pass_end(j-2)) & ~mask(min_B)
                    nxt[n]+=c*inv*(ones&possible)
        for n,value in enumerate(nxt):
            assert not ((value+rounding)&~bound_mask)
            states[n]=((value+rounding)>>PREC)&result_mask
    return [D((states[0]>>(LANE*B))%BASE)/UNIT for B in range(lanes)]

def costs(S,S1,a,t,step,cut,upper):
    assert S1>=S>0 and a>0 and step>0
    assert (t-cut if upper else t)>2*a
    assert a*S>6 and (not upper or cut>a)
    table=profile(S,S1,a,t,step,upper)
    if not upper:return table[0]
    lo=a*S;hi=cut*S
    total=D(0)
    for b in range(int(lo/step)+1,cup(hi/step)+1):
        l=max(lo,(b-1)*step); h=min(hi,b*step)
        if h<=l:continue
        err=D('.25')*l*(-l/2).exp()
        mass=((h/l).ln()+err)/(1-(-l).exp())
        total+=table[b]*(mass+TINY)
    return total+TINY
if __name__=='__main__':
    p=ArgumentParser()
    for key in ('S','S1','t','step'):p.add_argument(key,type=D)
    p.add_argument('--a',type=D,default=D('.093'));p.add_argument('--cut',type=D,default=D('.21'))
    p.add_argument('--lower',action='store_true')
    x=p.parse_args()
    print(costs(x.S,x.S1,x.a,x.t,x.step,x.cut,not x.lower),flush=True)
