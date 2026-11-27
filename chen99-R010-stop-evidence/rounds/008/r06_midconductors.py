"""Whole intermediate-conductor blocks, priced with the actual odd primorial cap."""
from decimal import Decimal as D,getcontext,ROUND_CEILING
from math import isqrt
from bisect import bisect_right
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations
getcontext().prec=45
ln2=D(2).ln();delta=D('.001');ell=(1+delta).ln()
odd_prime_logs=[];odd_primes=[]
h=D(0)
for p in range(3,1024,2):
    if not any(p%k==0 for k in range(3,isqrt(p)+1,2)):
        odd_primes.append(p)
        h+=D(p).ln()-D('1e-38')
        odd_prime_logs.append(h)

@lru_cache(None)
def merged_masks():
    small=(3,5,7,11,13)
    tail=[D(0)]
    for p in odd_primes:
        if p>13:tail.append(tail[-1]+D(p).ln()-D('1e-37'))
    masks=[]
    for k in range(len(small)+1):
        for group in combinations(small,k):
            log_g=sum((D(p).ln()-D('1e-37') for p in group),D(0))
            weight=D(1)
            for p in group:weight=weight*(3-D(1)/(p-2))+D('1e-37')
            masks.append((log_g,weight))
    return masks,tail

@lru_cache(None)
def merged_profile(jensen=False):
    """Positive step upper bound on max prod_{p|r}(3-1/(p-2)), r<=e^v."""
    masks,tail=merged_masks()
    if jensen:
        base_logs,base_weights=merged_profile(False)
        grid=D('.25'); grid_weights=[]; current=D(0)
        for tag in range(1002):
            cap=(tag+1)*grid
            score=D(0)
            for l,w in masks:
                u=cap-l
                if u<0:continue
                k=bisect_right(tail,u)-1
                assert k<len(tail)-1
                value=w if not k else w*(3-1/((u/k).exp()-2))**k
                score=max(score,value*(1+D('1e-34')))
            current=max(current,score);grid_weights.append(current)
        events=sorted(set([v for v in base_logs if v<=250]+[j*grid for j in range(1001)]))
        profile=[]; current=D(0)
        for v in events:
            w=min(base_weights[bisect_right(base_logs,v)-1],grid_weights[int(v/grid)])
            if w>current:current=w;profile.append((v,w))
        return tuple(v for v,w in profile),tuple(w for v,w in profile)
    jumps=[]
    for log_g,weight in masks:
        for n,log_tail in enumerate(tail):jumps.append((log_g+log_tail,weight*3**n*(1+D('1e-35'))))
    current=D(0);profile=[]
    for v,w in sorted(jumps):
        if w>current:
            current=w
            profile.append((v,w))
    return tuple(v for v,w in profile),tuple(w for v,w in profile)

def conductor_weight(v,merged_colours=False,jensen_colours=False):
    if merged_colours or jensen_colours:
        logs,weights=merged_profile(jensen_colours)
        i=bisect_right(logs,v)-1
        assert i>=0 and (v<=250 if jensen_colours else i<len(logs)-1)
        return weights[i]
    k=bisect_right(odd_prime_logs,v)
    assert k<len(odd_prime_logs)
    return D(3**k)

def prime_harmonic_error(S,x):
    # The owner proved the finite/conditional mixture valid for S>=179.
    if S>=179 and x>=D('.093'):return 2/S**2
    l=S*x;pi=D('3.14159265358979323846264338327950288')
    return max(2/S**2,(3*l+6)*(-l/2).exp()/(8*pi)+D('1e-35'))

def fees(lo,hi,t,c0,c1,a='.093',b='.326',short_length=False,outer_bound=None,width='.001',merged_colours=False,jensen_colours=False,geometry=None):
    S,E,t,c0,c1,a,b=map(D,(lo,hi,t,c0,c1,a,b))
    delta=D(width);ell=(1+delta).ln()
    # At log U>=72 the precise Schoenfeld moment bound is < .335; see round 010 r10 verification.
    assert 0<c0<c1<t< D('.5') and E>=S>0 and S/3>=72 and b*S>=72
    count=int(((c1-c0)*E/ln2).to_integral_value(rounding=ROUND_CEILING))
    gamma=(delta+(-b*S).exp()).sqrt() if short_length else D(1)
    result=[]
    if geometry is not None:assert len(geometry)==2 and all(len(row)==3 and min(row)>=0 for row in geometry)
    for index,(weight,r,x,y) in enumerate(((D('.5'),(1-a)/2,a,b),(D(1),(1-b)/2,b,1/D(3)))):
        norm=(D('1.000001')*D('.335')*((y/x).ln()+prime_harmonic_error(S,x))).sqrt()*((1+delta)/(1-2*(-S).exp()))*delta.sqrt()/(b*S)
        bins=1+(r-b)*E/ell
        # W is the left endpoint of a short prime box, X=N/W and Y>=W.
        ysum=(-b*S/2).exp()/(1-(-ell/2).exp())
        xsum=(-(1-r)*S/2).exp()/(1-(-ell/2).exp())
        total=D(0)
        for j in range(count):
            lowB=c0*S+j*ln2
            highB=c0*E+j*ln2
            M=conductor_weight(highB+ln2,merged_colours,jensen_colours)
            v=t*E-lowB
            if v<0:continue
            outer=D('2.05')*(1+3*v/2+3*v**2/8+v**3/48)
            if outer_bound is not None:outer=min(outer,outer_bound(v))
            reg=bins*(4*(highB-S/2).exp()+gamma*(-lowB).exp())+2*(ysum+gamma*xsum)
            if geometry is not None:
                G0,Gminus,Gplus=geometry[index]
                reg=min(norm*reg,G0*(4*(highB-S/2).exp()+gamma*(-lowB).exp())+2*(Gminus+gamma*Gplus))
            total+=M*outer*reg
        result.append(weight*total*(1+delta)*E**2/D('.74')*(norm if geometry is None else 1))
    return result

if __name__=='__main__':
    p=ArgumentParser()
    for v in ('lo','hi','depth','lower','higher'):p.add_argument(v)
    p.add_argument('--a',default='.093');p.add_argument('--b',default='.326')
    p.add_argument('--short-length',action='store_true')
    v=p.parse_args()
    vals=fees(v.lo,v.hi,v.depth,v.lower,v.higher,v.a,v.b,v.short_length)
    print(*vals,sum(vals))
