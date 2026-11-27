"""Apply the Selberg lcm cap before summing the complementary modulus s."""
from decimal import Decimal as D, ROUND_CEILING
from functools import lru_cache
from math import isqrt, prod, comb, factorial
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'008'))
from r06_midconductors import fees
from r06_outer import outer

@lru_cache(None)
def wheel(tag):
    v=D(tag)/4
    model=D('2.05')*(1+3*v/2+3*v*v/8+v**3/48)
    value=outer(v,True)
    if v>=40:
        value=min(value,D('.30453')*model)
    return value+D('1e-24')


@lru_cache(None)
def merged_wheel_data(limit,exclude=0):
    from r10_outer import PRIMES, bumps
    ps=tuple(p for p in PRIMES if p<=limit)
    rho=D(prod(p-1 for p in ps))/prod(ps)
    h=D('2.57' if limit==29 else '2.06')
    ds=[(D(0),D(1))]
    forbidden=() if not exclude else (exclude,) if isinstance(exclude,int) else tuple(exclude)
    assert all(p in ps[1:] for p in forbidden)
    for p in ps[1:]:
        if p in forbidden:continue
        color=D(3)-D(1)/(p-2)
        ds += [(l+D(p).ln()-D('1e-28'),c*color/(p-1)+D('1e-28')) for l,c in ds]
    return rho,h,ds,bumps(limit)

@lru_cache(None)
def merged_ratio(exclude=0):
    v=D(40);rho,h,ds,bump=merged_wheel_data(29,exclude)
    assert all(l+3*h<v for l,c in ds)
    old=[D('2.05')*c for c in (1,D('1.5'),D(3)/8,D(1)/48)]
    bounds=[]
    for j in range(4):
        n=sum(c*sum(D(comb(3,i))*rho**i/D(factorial(i))*comb(i,j)*(v-l-i*h)**(i-j) for i in range(j,4)) for l,c in ds)
        d=sum(old[i]*comb(i,j)*v**(i-j) for i in range(j,4))
        bounds.append(bump*n/d+D('1e-26'))
    return max(bounds)

@lru_cache(None)
def merged_wheel(tag,exclude=0):
    v=D(tag)/4
    model=D('2.05')*(1+3*v/2+3*v*v/8+v**3/48)
    rho,h,ds,bump=merged_wheel_data(13,exclude)
    total=D(0)
    for l,c in ds:
        if l>v:continue
        z=v-l
        a,b,e=(rho*max(0,z-j*h) for j in (1,2,3))
        total+=c*(1+3*a+D('1.5')*b*b+e**3/6)
    total=bump*total+D('1e-24')
    if v>=40:total=min(total,merged_ratio(exclude)*model+D('1e-24'))
    return min(total,wheel(tag))

@lru_cache(None)
def _selberg_k(s,e,t,shift):
    A=D('9.354')*(((1+t)*e)/(998*D(1000).ln())).exp()/(t*s/2)**2
    seeds=(3,5,7,11,13)
    profiles=[]
    for mask in range(1<<len(seeds)):
        divisors=[(D(0),D(1))]
        for j,p in enumerate(seeds):
            if mask>>j&1:
                divisors += [(x+D(p).ln(),k*D(p-1)/(p-2)) for x,k in divisors]
        log_known,P=divisors[-1]
        capacity=(1+t)*e-log_known+D('1e-25')
        outside=D(1)
        for p in range(17,1001,2):
            if any(p%i==0 for i in range(2,isqrt(p)+1)):continue
            capacity-=D(p).ln()
            if capacity<0:break
            outside*=D(p-1)/(p-2)
        else:raise ValueError('extend odd primes')
        profiles.append((outside*P/(t*s/2)**2+D('1e-36'),divisors))
    @lru_cache(None)
    def k(x):
        u=D('1.60')+(D(x)+shift)/2
        refined=max(scale*min(((u+z)/P)**2 for z,P in ds) for scale,ds in profiles)
        return min(D(1),A*u*u+D('1e-28')*bool(shift),refined+(D('1e-28') if shift else D('1e-31')))
    return k


def complement(low,high,level,shift=D(0),merged_colours=False,exclude_prime=0):
    s,e,t=map(D,(low,high,level));shift=D(shift)
    if not isinstance(exclude_prime,int):exclude_prime=tuple(sorted(set(exclude_prime)))
    assert not exclude_prime or merged_colours
    wheel_fn=(lambda tag:merged_wheel(tag,exclude_prime)) if merged_colours else wheel
    # The true lcm cap is independent of the allowed outer colours. Reuse
    # the exact same positive K(x) table for every conditioned p branch.
    k=_selberg_k(s,e,t,shift)
    @lru_cache(None)
    def cost_tag(vtag):
        # For each x interval use the largest Stieltjes CDF and exact k increment.
        if vtag<0:return D(0)
        V=D(vtag)/4
        total=k(0)*wheel_fn(vtag)
        x=D(0)
        while x<V and k(x)<1:
            y=min(V,x+1)
            total+=(k(y)-k(x))*wheel_fn(vtag-int(4*x))
            x=y
        return min(wheel_fn(vtag),total+D('1e-20'))
    def cost(v):
        return cost_tag(int((4*v).to_integral_value(rounding=ROUND_CEILING)))
    return cost

if __name__=='__main__':
    for s,t,d,k in ((275,'.429','.0035','.174'),(280,'.429','.003','.174'),(285,'.430','.0025','.174'),(290,'.431','.002','.170'),(295,'.432','.002','.170')):
        args=(s,s+5,t,k,'.213')
        old=sum(fees(*args,short_length=True,width=d))*D('.30453')
        new=sum(fees(*args,short_length=True,width=d,outer_bound=complement(s,s+5,t)))
        print(s,t,d,old,new,old-new,flush=True)
