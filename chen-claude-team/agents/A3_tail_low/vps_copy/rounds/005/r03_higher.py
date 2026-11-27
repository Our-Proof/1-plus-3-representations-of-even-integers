"""Integer enclosures for all segments of the one-dimensional linear sieve."""
from decimal import Decimal as D, getcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as Q

getcontext().prec = 42
n, scale = 16384, 10**22
upper_eg, lower_eg = D('1.78107243'), D('1.78107241')


def ceiling(a, b):
    return -(-a // b)


def envelopes(max_s):
    size = max_s*n+1
    Fl = [scale]*size
    Fu = Fl.copy()
    fl = [0]*size
    fu = fl.copy()
    for i in range(2*n, size-1):
        j = i-n
        fl[i+1] = fl[i] + Fl[j]//(j+1)
        fu[i+1] = fu[i] + ceiling(Fu[j+1], j)
        if i >= 3*n:
            Fl[i+1] = Fl[i] + fl[j]//(j+1)
            Fu[i+1] = Fu[i] + ceiling(fu[j+1], j)
    return Fl,Fu,fl,fu


Fl,Fu,fl,fu = envelopes(8)


def d(q):
    return D(q.numerator)/D(q.denominator)


def high(slo, shi):
    return 2*upper_eg*(D(Fu[ceiling(shi.numerator*n,shi.denominator)])/scale)/d(slo)


def low(s):
    return 2*lower_eg*(D(fl[(s.numerator*n)//s.denominator])/scale)/d(s)


def budget(L0, astr, alstr, al3str):
    a = Q(astr)
    b = Q(1,3)
    t = Q(1,2)-Q(alstr)
    t3 = Q(1,2)-Q(al3str)
    s, k = t/a, (t-b)/a
    eta, eps = D('.000392'), 1/D(41219)
    v, H = D('1e-10'), D('1e-12')
    L = D(L0)
    delta, U = D('.0001'), D('.74')
    h = (1+delta).ln()
    err0 = 3*(2-d(s)).exp()/d(s)
    M0 = (1-v)/d(a)*((1+eta)*(low(s)-108*eps*err0)-2*eta*(high(s,s)+106*eps*err0))-H
    N = 4096
    wi = (b-a)/N
    m, c = 0, 0
    for j in range(N):
        l = a+j*wi
        r = l+wi
        w = high((t-r)/a,(t-l)/a)
        m += d(wi/l)*w
        c += d(wi/(l*(1-l)))*d((1-l-b)/b).ln()
    J = d(b/a).ln()
    wf = high(k,k)+106*eps
    # F(k) is the maximum on the medium interval by monotonicity of linear F.
    M1 = ((1+eta)*(1+2/L)*(1+v)/(2*d(a)*(1-(-d(a)*L).exp()))
          *(m+106*eps*J+2*wf/L**2))+H
    M2 = (1+eta)*(1+v)/2*(2*upper_eg/d(t3)+106*eps/d(b))*(1+delta)*(1+4/L)*(
        c+2/L**2+(J+2/L**2)*(6*h/L+8/L**2))+H
    ap = D('1.5')*D('.195')/(U*L.sqrt())+H
    rect = 36*(1+delta).sqrt()/(U*h*L**3)+13*(1+delta)*L**5*(-d(a)*L/6).exp()/(U*h)+H
    cost = (D(165)/169).ln()+(D(87)/16-1)*D(5000000).ln()
    S1 = d(Q(alstr))*L-D('3.5')*L.ln()-cost
    S3 = d(Q(al3str))*L-6*L.ln()-cost
    print(L0,astr,alstr,al3str)
    print('M0 M1 M2 AP rectangle support1 support3 residual')
    residual=M0-M1-M2-ap-rect-H
    print(*(format(x,'.10f') for x in [M0,M1,M2,ap,rect,S1,S3,residual]))
    return residual


if __name__ == '__main__':
    assert budget(6000,'.098','.0165','.0202')>D('.05')
    assert budget(5000,'.089','.0198','.024')>D('.05')
    print('smallest tested numerical budget')
    budget(4600,'.089','.0214','.026')
