"""Certify a conductor-17 signed contribution using real middle factors and large-prime counts."""
import json
from pathlib import Path
from fractions import Fraction as F
from math import ceil,isqrt
from r02_gamma import gamma17
here=Path(__file__).resolve().parent

def log_bounds(x):
    k=x.bit_length()-1
    a=F(x-2**k,x+2**k)
    s=2*sum(a**i/i for i in (1,3,5,7,9))
    return k*F(693147,10**6)+s, k*F(693148,10**6)+s+2*a**11/(11*(1-a*a))

def pi(x):
    assert x>10**7
    lo,hi=log_bounds(x)
    return int(x/(hi-1)),int(x/(lo-F(11,10)))

def main():
    pilot=json.loads((here/'r02_middle.json').read_text())['parts'][-1]
    data=json.loads((here/'r02_extension.json').read_text())
    rows=data['rows']
    Wmin=pilot['wheel_min'];dmin=pilot['delta16_min']
    first=-(-(Wmin+dmin)//16)
    P0=pi(rows[0]['lo'])[1]
    lowers=[pi(r['hi'])[0]-pi(r['lo'])[1] for r in rows]
    assert min(lowers)>=0
    direct=sum(n*r['allowed_min'] for n,r in zip(lowers,rows))
    monotone=[];cap=2**63
    for r in rows:
        cap=min(cap,r['allowed_min']);monotone.append(cap)
    total=sum((a-b)*max(0,pi(r['hi'])[0]-P0) for r,a,b in zip(rows,monotone,monotone[1:]+[0]))
    L=first+max(total,direct)
    M=10229622480749400;G=F(-gamma17()[0],10**15)
    upper=ceil(G*17*(F(M,16)-L))
    delta=149294499270416
    required=ceil(F(M,16)-F(delta,1)/(17*G))
    print('pilot minimum in target 17-class; large-c direct and Abel:',first,direct,total)
    print('uniform real triple lower in prescribed h17 class, needed for h17 only:',L,required)
    print('one-sided conductor-17 bound; remaining of the ideal positive gap:',upper,delta-upper)
    return L,upper
if __name__=='__main__':main()
