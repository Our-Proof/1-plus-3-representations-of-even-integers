"""An integer/rational certificate for the Chen scalar budget and its three integrals."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt

S = 10**18


def down(x):
    return Q(x*S//1,S)


def up(x):
    return -down(-x)


def atanhlog(y):
    w = (y-1)/(y+1)
    assert 0 <= w <= Q(1,3)
    term, total = w, Q(0)
    for j in range(16):
        total += term/(2*j+1)
        term *= w*w
    return down(2*total), up(2*(total+term/(33*(1-w*w))))


@lru_cache(maxsize=2048)
def log(x):
    x = Q(x)
    assert x > 0
    if x < 1:
        lo, hi = log(1/x)
        return -hi, -lo
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    a,b = atanhlog(x)
    return a+k*LOG2[0], b+k*LOG2[1]


LOG2 = atanhlog(Q(2))


def exp(x):
    x = Q(x)
    if x < 0:
        lo,hi = exp(-x)
        return down(1/hi), up(1/lo)
    assert x <= 3
    total = sum(x**i/factorial(i) for i in range(27))
    return down(total), up(total+x**27/factorial(27)/(1-x/28))


def sqrt(x):
    y = isqrt((Q(x)*S*S)//1)
    return Q(y,S), Q(y+1,S)


def c_interval(n=512):
    a,b = Q(1,8),Q(1,3)
    h = (b-a)/n
    sums = [Q(0),Q(0)]
    for i in range(n+1):
        x = a+i*h
        coeff = 1 if i in (0,n) else 4 if i%2 else 2
        lo,hi = log(2-3*x)
        sums[0] += coeff*down(lo/(x*(1-x)))
        sums[1] += coeff*up(hi/(x*(1-x)))
    err = (b-a)**5*24*80*16**4/(180*n**4)
    return down(h*sums[0]/3-err), up(h*sums[1]/3+err)


def right_sum(fun,a,b,n=1024):
    h=(b-a)/n
    return h*sum(up(fun(a+j*h)) for j in range(1,n+1))


eps,eta,v = Q(1,41219),Q(392,10**6),Q(1,10**10)
e_lo,e_hi = Q(1781072,10**6),Q(1781073,10**6)
harmonic = sum(Q(1,k) for k in range(1,1025))
glo = harmonic-log(1024)[1]-Q(1,2048)
ghi = harmonic-log(1024)[0]-Q(1,2048)+Q(1,12*1024**2)
assert e_lo < exp(glo)[0] and exp(ghi)[1] < e_hi
clo,chi=c_interval()
assert Q('0.36308372') < clo <= chi < Q('0.36308374')
print('c interval',clo,chi)


def budget(L, alpha, switch, delta, beta1, beta3, density, sparse=False):
    L = Q(L)
    a,b,d,b1,b3,rho = map(Q,(alpha,switch,delta,beta1,beta3,density))
    cost = log(Q(165,169))[1]+Q(87,16)*log(5*10**6)[1]
    s1,s3=a*L-b1*log(L)[1]-cost,b*L-b3*log(L)[1]-cost
    assert min(s1,s3)>0
    t,t3 = Q(1,2)-a,Q(1,2)-b
    s,k = 8*t,8*(t-Q(1,3))
    el,eh = log(1+d)
    corr = 3*exp(2-s)[1]/s
    f = 2*e_lo*log(s-1)[0]/s
    F = 2*e_hi/s*(1+right_sum(lambda x:log(x-2)[1]/(x-1),Q(3),s))
    m0=8*(1-v)*((1+eta)*(f-108*eps*corr)-2*eta*(F+106*eps*corr))
    cut=t-Q(1,4)
    jh=right_sum(lambda x:exp(2-8*(t-x))[1]/x,Q(1,8),cut)+log(1/(3*cut))[1]
    I=e_hi/(4*t)*log(6*(3-8*a)/(3-18*a))[1]
    fstar=2*e_hi/k+106*eps
    m1=4*(1+eta)*(1+2/L)*(1+v)/(1-Q(1,10**15))*(I+106*eps*jh+2*fstar/L**2)
    m2=((1+eta)*(1+v)/2*(2*e_hi/t3+318*eps)*(1+d)*(1+4/L)
        *(chi+2/L**2+(log(Q(8,3))[1]+2/L**2)*(6*eh/L+8/L**2)))
    # All exponents of L evaluated by rational powers or bounded root bracketing.
    def power(x,y):
        y,z=y.numerator,y.denominator
        if y<0:
            lo,hi=power(x,Q(-y,z))
            return 1/hi,1/lo
        target=(x**y*S**z)//1
        lo,hi=0,1
        while hi**z<=target:
            hi*=2
        while hi-lo>1:
            mid=(hi+lo)//2
            if mid**z<=target:lo=mid
            else:hi=mid
        return Q(lo,S),Q(hi,S)
    ap=Q('.279')*rho*power(L,3-b1)[1]/Q('.74')
    rect=36*sqrt(1+d)[1]*power(L,3-b3)[1]/(Q('.74')*el)
    # Uniform exponential tails and extra quadrature/safety reserve.
    net=m0-m1-m2-ap-rect-Q('0.0000003')
    print('L, support slack, M0, M1, M2, AP, rectangle, net; scaled by 1e9')
    print(int(L),*[int(z*10**9) for z in (s1,s3,m0,m1,m2,ap,rect,net)])
    if sparse:
        assert a*L>3 # direct support estimate L^3 exp(-a L) is decreasing
    return net


assert budget(30000,'.004','.00525','1e-8','3.5','7','1')>Q('.0029')
assert budget(28700,'.004174','.004782','.0001','3.5','5.2','.416')>Q('.0001')
assert budget(25100,'.004100','.005440','.0001','1.88','5.2','3.7e-8',True)>Q('.00013')
assert budget(25070,'.0041043','.0054458','.0001','1.88','5.2','3.7e-8',True)>Q('.00005')

# Sufficient Mertens and exponential-tail inequalities on the entire ray.
L0=Q(25070)
negexp16=factorial(20)/(L0/16)**20
assert L0/8>25 and L0**2*(3*L0/64)*negexp16<1
assert 4*L0*negexp16<Q('1e-10')
assert Q(10**10)*L0**5*factorial(100)/(L0/96)**100<Q('0.0000003')
# Global support rho from the finite accepted-divisor count and a rough-factor sieve.
T=Q(5000000)
U=Q(165,169)*T**5  # Remaining fractional power is checked after taking 16th powers.
A=655257348020585286337311701158
assert (4*A*992601)**16 < U**16*T**7
logT=log(T)[0]
merterr=3*log(T)[1]/(8*Q('3.14')*sqrt(T)[0])
assert (1+merterr)/(e_lo*logT) < Q('.0365')
assert (1+log(T)[1])**125/factorial(125)<Q('1e-7')
assert 125*log(T+1)[1] + 7*log(10)[1] < Q('.49')*L0
assert Q('.0365002')/992601<Q('3.7e-8')
