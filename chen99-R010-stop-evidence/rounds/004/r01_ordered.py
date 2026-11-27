"""Positive, outward-rounded bound on first failures; the largest prime sieved is 1000."""
from fractions import Fraction as F
from math import factorial, isqrt

T = 10**11
SCALE = 10**24
primes = [n for n in range(7,1001) if all(n % d for d in range(2,isqrt(n)+1))]

def ceil_ratio(n, d):
    return (n+d-1)//d

def up(x):
    return ceil_ratio(x.numerator*SCALE, x.denominator)

def log_bounds(x):
    w = (x-1)/(x+1)
    assert 0 <= w < 1
    lower = 2*sum(w**k/k for k in range(1,160,2))
    return lower, lower+2*w**161/(161*(1-w*w))

log10_low = F(23025,10000)
assert log_bounds(F(10))[0] > log10_low

def floor_root(x, n):
    lo, hi = 0, 1 << ((x.bit_length()+n-1)//n)
    while hi-lo>1:
        mid = (lo+hi)//2
        if mid**n <= x:
            lo = mid
        else:
            hi = mid
    return lo

def recip_tail(index, n, floor_right, ratio):
    # BJS Lemma 16 applied to two endpoints up to 10^11.
    return (log_bounds(ratio)[1]
            +2/(isqrt(floor_right)*F(11*index,n)*log10_low))

common = recip_tail(1,1,T,F(11,3))
A = sum(F(1,p-1) for p in primes)+common+F(1,1000)
log_V_inverse = sum(F(1,p-2) for p in primes)+common+F(1,999)+F(1,1000)
mass_cap, V_inverse = F(2522,1000), F(1338,100)
assert A < mass_cap
assert log_V_inverse < log_bounds(V_inverse)[0]

def order_tail(m):
    return mass_cap**m/factorial(m)/(1-mass_cap/(m+1))

def bin_caps(n):
    floors = [floor_root(T**i,n) for i in range(n+1)]
    caps = []
    for i in range(1,n+1):
        left, right = floors[i-1:i+1]
        mass = sum(F(1,p-1) for p in primes if left<p<=right)
        if right>1000:
            ratio = F(i,i-1) if left>=1000 else F(11*i,3*n)
            mass += recip_tail(i,n,right,ratio)+F(1,max(left,1000))
        caps.append(up(mass))
    return caps

def upper_mass(n, u_values):
    # With at most 32 factors the total degree never exceeds 32*n.
    dmax = 32*n
    states = [SCALE]+[0]*dmax
    bounds = {u:0 for u in u_values}
    for i,cap in reversed(list(enumerate(bin_caps(n),1))):
        if not cap:
            continue
        nonempty = [0]*(dmax+1)
        power = SCALE
        for k in range(1,min(32,dmax//i)+1):
            power = ceil_ratio(power*cap,k*SCALE)
            shift = i*k
            for j in range(dmax-shift+1):
                nonempty[j+shift] += ceil_ratio(states[j]*power,SCALE)
        for u in u_values:
            first_degree = (n*u-2*i).__floor__()+1
            bounds[u] += sum(nonempty[max(0,first_degree):])
        states = [a+b for a,b in zip(states,nonempty)]
    return {u:V_inverse*(F(x,SCALE)+order_tail(33)) for u,x in bounds.items()}

for u in (16,20):
    val=V_inverse*order_tail(u-1)
    print("cardinality", u, float(val))
    assert val < F(1,35000)
for n,us in [(16,[F(31,4),F(8)]),(64,[F(15,2)])]:
    for u,val in upper_mass(n,us).items():
        print("log bins", n, str(u), float(val))
        assert val < F(1,35000)

# Independent coarse rational evaluation of R09's three outer expressions.
def wide_log(x):
    k = 0
    while x >= 2:
        k += 1
        x /= 2
    lo2, hi2 = log_bounds(F(2))
    lo, hi = log_bounds(x)
    return lo+k*lo2, hi+k*hi2

eps, eta = F(1,50000), F(1,35000)
delta, v = F(1,10**8), F(1,10**10)
Emin, Emax = F(1781072,10**6), F(1781073,10**6)
J = log_bounds(F(8,3))[1]
# Recover an upper bound on c by a decreasing-integrand upper rectangular sum.
hmesh=F(5,24*2048)
c_upper=F(0)
for j in range(2048):
    t=F(1,8)+hmesh*j
    x=2-3*t
    w=(x-1)/(x+1)
    log_up=2*sum(w**k/k for k in range(1,10,2))+2*w**11/(11*(1-w*w))
    c_upper+=F(up(hmesh*log_up/(t*(1-t))),SCALE)
assert c_upper < F(364,1000)

for L,u,alpha in [(160000,F(20),F(4,1000)),(71000,F(15,2),F(4,1000)),
                  (65000,F(15,2),F(434,100000))]:
    t=F(1,2)-alpha
    s,k=8*t,8*(t-F(1,3))
    H=F(107,1000)
    assert 3/s < H*sum((s-2)**j/factorial(j) for j in range(16))
    f=2*Emin/s*log_bounds(s-1)[0]
    FF=2*Emax/s*(1+(s-3)*log_bounds(s-2)[1]/2)
    M0=8*(1-v)*(f-108*eps*H-eta*(FF+106*eps*H))
    fstar=2*Emax/k+106*eps
    iq=Emax/(4*t)*wide_log(6*(3-8*alpha)/(3-18*alpha))[1]
    M1=4*(1+eta)*(1+F(2,L))*(1+v)*(1+F(1,10**20))*(iq+106*eps*J+2*fstar/L**2)
    M2=(1+eta)*(1+v)/2*(2*Emax/t+318*eps)*(1+delta)*(1+F(4,L))*(F(364,1000)+F(2,L**2)+(J+F(2,L**2))*(6*delta/L+F(8,L**2)))
    budget=alpha*L-8*wide_log(F(L))[1]-u*11*wide_log(F(10))[1]-wide_log(F(15))[1]
    net=M0-M1-M2-F(1,10**11)
    assert budget>0 and net>0
    print("scalar", L, float(budget), float(M0), float(M1), float(M2), float(net))
