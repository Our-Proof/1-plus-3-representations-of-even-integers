"""Upper bound for the ordinary Selberg lcm AP coefficient on a real cell."""
from decimal import Decimal as D, getcontext
from functools import lru_cache
from itertools import combinations
from math import prod

getcontext().prec = 48

@lru_cache(maxsize=None)
def cube_root(n):
    return D(n)**(D(1)/3)

@lru_cache(maxsize=None)
def scale_error(n,num,den):
    return D(n)**(1-D(num)/den)

def coefficient(low, high, min_w, max_w, a, small_primes=(3,5,7), moments=(), mask_prefactors=None):
    """R=N^w, z=N^a. The returned value multiplies the normalized AP error."""
    low,high,min_w,max_w,a=map(D,(low,high,min_w,max_w,a))
    assert 300<=low<=high<=500 and 0<min_w<=max_w<2*a
    assert D('.093')<=a and a*low>=D('27.9')
    assert set(small_primes)<=set((3,5,7,11,13))
    log_r=min_w*low
    base_error=D(2486)*(-log_r/3).exp()
    required={1,*small_primes}
    required.update(p*q for p,q in combinations(small_primes,2))
    errors={n:base_error*cube_root(n) for n in required}
    for num,den,cap in moments:
        s=D(num)/den
        v=D(cap)*(-(1-s)*log_r).exp()
        for n in required:
            errors[n]=min(errors[n],v*scale_error(n,num,den))
    error=errors[1]
    lost=D(0)
    if min_w>a:
        prime_count=D('1.04') if a*low>=D('32.55') else D('1.05')
        log_y=(min_w-a)*low+(a/(prime_count*min_w)).ln()
        if log_y>0:
            main=log_y+D('.27')-D('.27')*(-log_y).exp()-D('33.7')*(-log_y/3).exp()
            lost=max(D(0),main/(max_w*high))
    base=(1+error-lost)**2
    worst=D(0)
    all_primes=set(small_primes)
    for size in range(len(all_primes)+1):
        for omitted in combinations(small_primes,size):
            remaining=sorted(all_primes-set(omitted))
            # P_N includes every omitted prime. Retaining these is sufficient.
            normalization=prod(D(p-1)/(p-2) for p in omitted)
            best=base
            for count in range(1,len(remaining)+1):
                for subset in combinations(remaining,count):
                    value=base
                    for p in subset:
                        c=D(4)/(p*p*(p-1))
                        value-=c*max(D(0),1-lost-errors[p])**2
                    for p,q in combinations(subset,2):
                        cp=D(4)/(p*p*(p-1))
                        cq=D(4)/(q*q*(q-1))
                        value+=cp*cq*(1+errors[p*q])**2
                    best=min(best,value)
            if mask_prefactors is None:
                adjusted=best/normalization
            else:
                adjusted=best*mask_prefactors[omitted]
            worst=max(worst,adjusted)
    assert worst>0
    return worst+D('1e-36')
