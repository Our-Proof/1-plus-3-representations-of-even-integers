"""Reproduce the conservative rectangle and sieve budget at either endpoint."""

from decimal import Decimal, getcontext
import argparse

getcontext().prec = 45
D = Decimal


def upper_integral(increasing, left, right, n=1024):
    width = (right - left) / n
    return width * sum(increasing(left + j * width) for j in range(1, n + 1))


parser = argparse.ArgumentParser()
parser.add_argument("--endpoint", type=int, choices=(30000, 31000), default=31000)
endpoint = parser.parse_args().endpoint
L = D(endpoint)
eta = D("0.000392" if endpoint == 30000 else "0.00058")
epsilon = 1 / D(41219)
delta = D("1e-8")
ell = (1 + delta).ln()
v = D("1e-10")
alpha, t = D(".004"), D(".496")
alpha_switch = D(".00525" if endpoint == 30000 else ".0051")
t_switch = D(".5") - alpha_switch
s = 8 * t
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

scaled_ap = D(".279") / (D(".74") * L.sqrt())
scaled_rect = 36 * (1+delta).sqrt() / (D(".74") * ell * L**4)
scaled_rect += 13 * (1+delta) * L**5 * (-L/96).exp() / (D(".74") * ell)
support_cost = (D(165)/169).ln() + D(87)/16*D(5000000).ln()
print("main terms", lower_main, prime_main, switch_main)
print("rectangle", scaled_rect)
for name, density in (("all", D(1)), ("square-free", D(".608"))):
    print(name, lower_main-prime_main-switch_main-density*scaled_ap-scaled_rect)
print("support slacks", alpha*L-D("3.5")*L.ln()-support_cost,
      alpha_switch*L-7*L.ln()-support_cost)
