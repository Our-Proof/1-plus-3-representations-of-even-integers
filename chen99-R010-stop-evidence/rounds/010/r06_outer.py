"""A wheel bound for the three-colour outer sum on odd squarefree integers."""
from decimal import Decimal as D,getcontext
from functools import lru_cache
from math import gcd,isqrt,prod
getcontext().prec=50
wheel=(2,3,5,7,11,13)
Q=prod(wheel); den=D(prod(p-1 for p in wheel))/Q
tiny=D('1e-29')

@lru_cache(None)
def certificate():
    # Bound the reduced harmonic measure by a unit at zero plus den times Lebesgue.
    sc=1<<55;H=0;phi=prod(p-1 for p in wheel)
    for m in range(1,Q+1):
        if gcd(m,Q)!=1:continue
        H+=(sc+m-1)//m
        if m>1:
            k=m.bit_length()-1;bit=1<<k
            u=693*k*(m+bit)+2000*(m-bit);v=1000*(m+bit)
            # log m >= .693 k + 2(m-bit)/(m+bit).
            assert (1000*H-603*sc)*Q*v<=1000*sc*phi*u
    end=D(H)/sc-den*D(Q).ln()+tiny
    assert end+D(3*2**len(wheel))/Q<D('.603')
    # Euler bump for p>13. All primes after 1000 together cost at most exp(.003).
    tail=D('.003').exp()
    for p in range(17,1000):
        if all(p%k for k in range(2,isqrt(p)+1)):
            tail*=1+D(3)/(p*(p-1))
    return tail+tiny

@lru_cache(None)
def smalls():
    w=[(D(0),D(1))]
    for p in wheel[1:]:
        w+= [(l+D(p).ln()-tiny,c*3/(p-1)) for l,c in w]
    return w

@lru_cache(None)
def outer(v,delayed=False):
    assert v<=1000
    if v<0:return D(0)
    total=D(0)
    for l,c in smalls():
        if l>v:continue
        z=(v-l)*den
        if delayed:
            shift=D('2.06')*den
            assert D('.603')+shift<1
            total+=c*(1+3*max(D(0),z-shift)+D('1.5')*max(D(0),z-2*shift)**2+max(D(0),z-3*shift)**3/6)
        else:
            total+=c*(1+3*z+D('1.5')*z**2+z**3/6)
    return certificate()*total+tiny

if __name__=='__main__':
    for v in map(D,(25,50,70,80,90,100,120,140)):
        orig=D('2.05')*(1+3*v/2+3*v*v/8+v**3/48)
        print(v,outer(v),outer(v)/orig)

def conductor_count(v):
    """The factor multiplying R in the bound for sum_{r<=R} mu²(r) 3^omega(r)."""
    assert v<=1000
    if v<0:return D(0)
    rho=D(4)/15; atom=D('1.2'); ret=D(0)
    # Since A(x)-rho(x-1) is 30-periodic, the exact integer inequalities suffice.
    assert all(15*sum(gcd(n,30)==1 for n in range(1,j+1))<=4*(j-1)+18 for j in range(1,31))
    for g,w in ((1,1),(3,3),(5,3),(15,9)):
        h=v-D(g).ln()
        if h < -tiny: continue
        h=max(D(0),h)
        inv=(-h).exp()
        f=atom**3*inv+3*atom**2*rho*(1-inv)+3*atom*rho**2*(h-1+inv)+rho**3*(h*h/2-h+1-inv)
        ret+=D(w)*f/g
    return ret+tiny
