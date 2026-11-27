"""Forward scalar check of the 400--405 positive large-prime first-failure cost."""
from collections import defaultdict
from math import ceil, exp, log
from pathlib import Path
import runpy

S,S1,a,t,step,cut=400,405,.093,.492,.20,.21
lo0=log(1500000)*S/S1
z=a*S
d=t*S
states=defaultdict(float)
for b in range(int(z/step)+1,ceil(cut*S/step)+1):
    lower=max(z,(b-1)*step)
    upper=min(cut*S,b*step)
    if lower<upper:
        states[(0,b)]=(log(upper/lower)+.25*lower*exp(-lower/2))/(1-exp(-lower))
answer=0.
degree=int((d-z)/lo0)+2
for k in reversed(range(int(lo0/step)+1,ceil(z/step)+1)):
    low=max(lo0,(k-1)*step)
    high=min(z,k*step)
    if high<=low:continue
    eps=.000047127
    for threshold,err in ((5000000,.000024261),(3500000,.000033310),(2000000,.000042861)):
        if low>log(threshold):
            eps=err
            break
    mu=log(high/low)+log(1+eps)
    if low>=22:
        err=lambda v:.12*v*exp(-v/2)
        mu=min(mu,(log(high/low)+err(low)+err(high))/(1-exp(-low)))
    price=(1+.000047127)*z/low
    next_states=states.copy()
    for (n,b),mass in states.items():
        factor=1
        for j in range(1,degree-n+1):
            factor*=mu/j
            tested=(n+j)%2==1
            prefix_can_pass=lambda last:last<=0 or (b-n-1+(last-1)*(k-1))*step+3*low<d+1e-10
            can_fail=(b+(j-1)*k)*step+3*high>=d-1e-10
            if tested and can_fail and prefix_can_pass(j-2):
                answer+=mass*factor*price
            if not prefix_can_pass(j if tested else j-1):
                break
            next_states[n+j,b+j*k]+=mass*factor
    states=next_states
print('forward floating cross-check',answer)
assert abs(answer-.023184994)<2e-8
