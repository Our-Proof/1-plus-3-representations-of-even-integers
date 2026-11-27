"""Rational bounds for the reflected second-moment estimate on the finite gap."""
from fractions import Fraction as Q


def log_bounds(value):
    """Range reduction followed by two-sided geometric control of the log series."""
    power = 0
    while value >= 2:
        value /= 2
        power += 1
    assert value >= 1
    def atanh_series(v):
        z = (v-1)/(v+1)
        n = 32
        total = 2*sum(z**(2*j+1)/(2*j+1) for j in range(n))
        tail = 2*z**(2*n+1)/((2*n+1)*(1-z*z))
        return total, total+tail
    lo,hi = atanh_series(value)
    a,b = atanh_series(Q(2))
    return lo+power*a, hi+power*b


if __name__=='__main__':
    h=Q('3994737.5')
    a=Q(1,10**13)
    c=3*Q('2.5571')*(2*log_bounds(Q(2))[1]-1)/(Q(1,8)-a**3)
    v=425-log_bounds(h/Q('2.0001'))[0]
    assert c<Q('23.70703946') and 0<v<Q('410.492709')
    assert c*v*v<Q('3994737.235')<h
    assert h/Q(10**20)<=a
    print('h =',h,'; even positions from N =',h//2)

    # The weighted first moment gives a uniform smaller coefficient.
    b=Q(5,11)
    variance=1-4*b/3+b*b/2
    first=Q(1,6)-b*b/3+b**3/6-2*a**3/(3*b)-8*(1-b)*Q('0.00000005331')
    c=Q('2.5571')*variance/first
    assert c<Q('11.208')
    for top,h in ((425,Q('1895461.98')),(350,Q('1270153'))):
        v=top-log_bounds(h/Q('2.0001'))[0]
        assert h/Q(10**20)<=a and c*v*v<h
        print('log endpoint, guaranteed number of even positions:',top,h//2)
