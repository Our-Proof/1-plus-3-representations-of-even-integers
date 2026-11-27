"""Directed rational budget for the variable-cutoff sieve at log N = 4600, 5000 and 6000."""
from fractions import Fraction as F
from math import ceil, factorial, isqrt

SCALE = 10**16

def upper(x):
    return F(ceil(x * SCALE), SCALE)

def lower(x):
    return -upper(-x)

def log_bounds(x):
    """Reduce to [1,4), then bound log using 48 atanh terms."""
    if x < 1:
        lo, hi = log_bounds(1 / x)
        return -hi, -lo
    if x >= 4:
        lo, hi = log_bounds(x/2)
        a, b = log_bounds(F(2))
        return lo+a, hi+b
    t = (x - 1) / (x + 1)
    t2 = t*t
    n, d = t2.numerator, t2.denominator
    # Fixed point steps keep the interval, including all division roundoff.
    lo = hi = 0
    for j in range(95, 0, -2):
        lo = (SCALE*d + j*n*lo)//(j*d)
        hi = -(-(SCALE*d + j*n*hi)//(j*d))
    return lower(2*t*lo/SCALE), upper(2*t*hi/SCALE + 2*t**97/(97*(1-t2)))

def exp_lower(x, order):
    return sum(x**j / factorial(j) for j in range(order+1))

def budget(L):
    a, b = F('.0985' if L == 5000 else '.098'), F(1,3)
    t, t3 = ((F('.4836'),F('.47694')) if L == 5000 else (F('.4835'),F('.4798')))
    eta, eps, v = F('.000392'), F(1,41219), F('1e-10')
    delta, U = F('.0001'), F('.74')
    gamma_lo, gamma_hi = F('1.781072'), F('1.781073')
    if L == 4600:
        a, t, t3 = F(".089"), F(".4786"), F(".474")
    s = t/a
    size = 1024
    # log(x-2)/(x-1) increases on [3,5] by differentiation.
    values = [F(0)]
    below = [F(0)]
    for j in range(1, 2*size+1):
        x = 3 + F(j,size)
        term = log_bounds(x-2)[1]/(size*(x-1))
        values.append(values[-1]+upper(term))
        left = x - F(1,size)
        below.append(below[-1]+lower(log_bounds(left-2)[0]/(size*(left-1))))
    def upper_F(x):
        idx = max(0,ceil((x-3)*size))
        return upper(2*gamma_hi*(1+values[idx])/x)
    f = 2*gamma_lo*log_bounds(s-1)[0]/s
    if s > 4:
        # Integrate the positive correction to sf from 4 to s.
        # Each complete grid cell uses its left integral and its right denominator.
        end = ((s-4)*size).__floor__()
        extra = sum(below[j]/(size*(3+F(j+1,size))) for j in range(end))
        f += 2*gamma_lo*extra/s
    f_upper_at_s = upper_F(s) if s <= 5 else 2*gamma_hi/3
    corr = 3 / (s*exp_lower(s-2,30))
    m0 = (1-v)/a*((1+eta)*(f-108*eps*corr)-2*eta*(f_upper_at_s+106*eps*corr))
    medium = triple = F(0)
    width = (b-a)/(2*size)
    for j in range(2*size):
        lo = a+j*width
        hi = lo+width
        medium += upper(width*(upper_F((t-hi)/a)+106*eps)/lo)
        triple += upper(width*log_bounds(2-3*lo)[1]/(lo*(1-lo)))
    m1 = ((1+eta)*(1+F(2,L))*(1+v)/(2*a*(1-F(1,10**15)))
          *(medium + 2*(upper_F((t-b)/a)+106*eps)/L**2))
    assert exp_lower(a*L,20)>10**15
    ell_lo, ell_hi = log_bounds(1+delta)
    j_upper = log_bounds(b/a)[1]
    m2 = ((1+eta)*(1+v)/2*(2*gamma_hi/t3+318*eps)*(1+delta)*(1+F(4,L))
          *(triple+F(2,L**2)+(j_upper+F(2,L**2))*(6*ell_hi/L+F(8,L**2))))
    ap_coefficient = F('.2925') if L == 4600 else F('.285')
    ap = ap_coefficient/(U*F(isqrt(L*SCALE*SCALE),SCALE))
    rect_power = F(1,L**3)
    if L == 5000:
        accepted = 655257348020585286337311701158
        # Both ordinary branches share level t; retain the weaker .04 rough density.
        ap = F('.285')/U*4*accepted*F('.04')*L**3/(5_000_000*exp_lower((F('.5')-t)*L,160))
        rect_power = F(SCALE, L**2 * isqrt(L*SCALE*SCALE))
    rect = (36*(1+delta)*rect_power/(U*ell_lo)
            + 13*(1+delta)*L**5/(U*ell_lo*exp_lower(a*L/6,120)))
    net = m0-m1-m2-ap-rect-F('0.0000003')
    print('M0 lower; M1, M2, AP, rect upper; net lower (units 1e-8)')
    print(*(v*10**8//1 if i in (0,5) else ceil(v*10**8)
            for i,v in enumerate((m0,m1,m2,ap,rect,net))))
    if L == 4600:
        cost = log_bounds(F(165,169))[1] + F(71,16)*log_bounds(F(5_000_000))[1]
        support1 = (F(1,2)-t)*L-F(7,2)*log_bounds(F(L))[1]-cost
        support3 = (F(1,2)-t3)*L-6*log_bounds(F(L))[1]-cost
        assert support1 > F('.4974') and support3 > F('.5728')
        assert net > F('.0059')
    assert net > F('.001')

if __name__ == '__main__':
    for endpoint in (4600,5000,6000):
        print(endpoint)
        budget(endpoint)
