"""Independent rational lower bound for the two switching regions at log N=3600."""
from fractions import Fraction as Q
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'006'))
from lead_budget import exp_lower, log_bounds, lower, upper


def inverse_fifth_upper(n):
    lo, hi = 0, (1 << ((n.bit_length()+4)//5)) * 10**9
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**5 <= n*10**45:
            lo = mid
        else:
            hi = mid
    return Q(10**9,lo)


def budget(L):
    n = 2048
    a, b = Q('.093'), Q('.304')
    t1, t2, t3 = Q('.4733'), Q('.479'), Q('.4729')
    eps, delta = Q('.000047127'), Q('.003')
    if L == 3000:
        delta = Q('.001')
        t1, t2, t3 = Q('.4679'), Q('.4787'), Q('.4716')
    eglo, eghi, U = Q('1.781072'), Q('1.781073'), Q('.74')
    eta, eta_lo, eta_m, eta_s = [Q(x,2**58) for x in
        (33467983575835,33133577174148,1451170582902130,538539782748017)]
    assert a+3*b>=1 and 4*b>=1 and t2-b>a and t3>b
    # A second-order solution of the linear-sieve delay equations suffices here.
    il = [Q(0)]
    iu = [Q(0)]
    for j in range(2*n):
        x = 3+Q(j,n)
        y = 3+Q(j+1,n)
        il.append(il[-1]+lower(log_bounds(x-2)[0]/(n*(x-1))))
        iu.append(iu[-1]+upper(log_bounds(y-2)[1]/(n*(y-1))))
    def upper_F(s):
        assert 1<=s<=5
        return 2*eghi*(1+iu[max(0,ceil(n*(s-3)))])/s
    s = t1/a
    assert 5<s<6
    corr = 3/(s*exp_lower(s-2,30))
    extra = sum(il[j]/(n*(3+Q(j+1,n))) for j in range(int((s-4)*n)))
    f = 2*eglo/s*(log_bounds(s-1)[0]+extra)
    m0 = (1-Q('1e-10'))/a*((1+eta)*(f-108*eps*corr)-(eta+eta_lo)*(2*eghi/3+106*eps*corr))
    def grid(lo, hi):
        width = (hi-lo)/n
        for i in range(n):
            left = lo+i*width
            yield left, left+width, width
    medium = Q(0)
    for left,right,width in grid(a,b):
        s_right = (t2-right)/a
        # h(s)e^2 <= 1; on s>=3 also use exp(2-s)<=1/(1+s-2).
        correction = Q(1) if s_right<3 else 3/(s_right*(s_right-1))
        medium += upper(width*(upper_F(s_right)+106*eps*correction)/left)
    v1 = 1+Q('1e-10')
    m1 = (1+eta_m)*(1+Q(2,L))*v1/(2*a*(1-Q('1e-15')))*(
        medium+2*(upper_F((t2-b)/a)+106*eps)/L**2)
    ell_lo,ell_hi = log_bounds(1+delta)
    def switched(lo,hi,diagonal):
        c = Q(0)
        for u,_,width in grid(lo,hi):
            v = u if diagonal else b
            c += upper(width*log_bounds((1-u-v)/v)[1]/(u*(1-u)))
        j = log_bounds(hi/lo)[1]
        return (1+eta_s)*v1*(2*eghi/t3+106*eps/b)*(1+delta)*(1+Q(4,L))*(
            c+Q(2,L**2)+(j+Q(2,L**2))*(24*ell_hi/L+Q(8,L**2)))
    m2 = switched(a,b,False)/2
    m3 = switched(b,Q(1,3),True)
    inv = inverse_fifth_upper(L*L)
    ap = Q('.195')/U*(Q(1,60)+inv/2)
    rect = 3*(36*(1+delta)*inv/(L**2*U*ell_lo)+
              13*(1+delta)*L**5/(U*ell_lo*exp_lower(a*L/6,120)))
    if L == 3000:
        # Strict bound measured by the independent parity-only support counter.
        from lead_support import upper_support
        count = upper_support()
        first = Q('.195')/U*inverse_fifth_upper(L**3)
        second = Q('.195')*Q('.082')*count*L**3/(2*U*1_500_000*exp_lower((Q('.5')-t2)*L,140))
        ap = first+second
        rect = Q('.000107')
    assert 5 < s < 6
    alpha = [Q(1,2)-t for t in (t1,t2,t3)]
    beta = [Q('3.6'),2,4] if L==3000 else [Q('3.5'),Q('3.4'),Q('5.4')]
    slack = [x*L-y*log_bounds(Q(L))[1]-log_bounds(Q(3,25))[1]-
             (Q(k,16)-1)*log_bounds(Q(1_500_000))[1] for x,y,k in zip(alpha,beta,(94,72,78))]
    assert min(slack)>Q('.1')
    net = m0-m1-m2-m3-ap-rect-Q('0.000001')
    print('M0 down; M1, M2, M3, AP, rectangles up; balance down (units 1e-8)')
    print(*(x*10**8//1 if i in (0,6) else ceil(x*10**8)
            for i,x in enumerate((m0,m1,m2,m3,ap,rect,net))))
    assert net>Q('.001')

if __name__=='__main__':
    for L in (3600,3000):
        print(L)
        budget(L)
