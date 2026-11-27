"""Check the proposed 21000 candidate using upper rectangle integration."""

from decimal import Decimal, getcontext

getcontext().prec = 45
D = Decimal


def upper_integral(increasing, left, right, n=1024):
    width = (right - left) / n
    return width * sum(increasing(left + j * width) for j in range(1, n + 1))


L=D(21000)
eta=D(".000392")
epsilon = 1 / D(41219)
delta = D(".00005")
ell = (1 + delta).ln()
v = D("1e-10")
a1,a2,a3=map(D,(".0042109",".0040877",".0050166"))
alpha,t,t_switch=a2,D(".5")-a2,D(".5")-a3
s = 8 * (D(".5")-a1)
k = 8 * (t - 1 / D(3))
gamma_lo, gamma_hi = D("1.781072"), D("1.781073")
correction = 3 * (2 - s).exp() / s
lower_f = 2 * gamma_lo * (s - 1).ln() / s
upper_F = 2 * gamma_hi / s * (
    1 + upper_integral(lambda x: (x - 2).ln() / (x - 1), D(3), s)
)
lower_main = 8 * (1 - v) * (
    (1 + eta) * (lower_f - 108 * epsilon * correction)
    - 2 * eta * (upper_F + 106 * epsilon * correction)
)

boundary = t - 1 / D(4)
jh = upper_integral(lambda x: (2 - 8 * (t-x)).exp() / x, 1/D(8), boundary)
jh += (1 / (3*boundary)).ln()
weight_integral = gamma_hi / (4*t) * (6*(3-8*alpha)/(3-18*alpha)).ln()
weight_sup = 2 * gamma_hi / k + 106 * epsilon
prime_main = 4 * (1 + eta) * (1 + 2/L) * (1 + v) / (1 - D("1e-15")) * (
    weight_integral + 106 * epsilon * jh + 2 * weight_sup / L**2
)
switch_main = (1+eta) * (1+v) / 2 * (2*gamma_hi/t_switch + 318*epsilon) * (
    (1+delta) * (1+4/L) * (D(".363084") + 2/L**2
    + ((D(8)/3).ln() + 2/L**2) * (6*ell/L + 8/L**2))
)


U=D(".74")
T=D(5000000)
A=D(655257348020585286337311701158)
P=D(".186")
ap=(4*A*D(".04")/T)*P/U*L**3*((-a1*L).exp()+(-a2*L).exp()/2)
rect=D(".21")*D("15.6")*D("4.76")*(delta*(1+delta)).sqrt()*L**(D(2)-D("3.71"))/(U*ell)
C=(D(165)/169).ln()+D(71)/16*T.ln()
slacks=[a*L-b*L.ln()-C for a,b in zip((a1,a2,a3),map(D,("2.01","1.75","3.71")))]
print("mains",lower_main,prime_main,switch_main, "costs",ap,rect, "net",lower_main-prime_main-switch_main-ap-rect,"slacks",slacks)
