"""Evaluate BJS's normalized coefficient using independent outward margins."""

from decimal import Decimal as D, getcontext

getcontext().prec = 48
one = D(1)
alpha = D('1e-5')
epsilon = D('3.1e-6')
width = D('4e-4')
K = D('32.7')
L = K.exp()
c = 4 - 8 * alpha - 160 * K / L
g_lo = D('.5772156649').exp()
g_hi = D('.5772156650').exp()
e1 = one / 57
e2 = one / 57

# On [3,c] the derivative of log(t-2)/(t-1) is positive.
step = (c - 3) / 4096
def integrand(t):
    return (t - 2).ln() / (t - 1)
right_sum = step * sum(integrand(3 + i * step) for i in range(1, 4097))
F_hi = 2 * g_hi * (1 + right_sum) / c
f_lo = 2 * g_lo * (c - 1).ln() / c
m_chain = max(1 - f_lo, F_hi - 1)
H = 3 * (2 - c).exp() / c
a_loss = D('1e-14')
raw_a = 8 * (f_lo - e1 * (1-f_lo) - (1+e1)*epsilon*107*H
             - (3*e1+a_loss)*(m_chain+epsilon*107*H) - a_loss)
# Covers the finite endpoint terms given the AP inequalities in the note.
end = D('1e-11')
lower_a = raw_a - end
upper_b = D('4.0002')*(1+e1)*(
    g_hi/4*(D(6).ln()+((3-8*alpha)/(3-18*alpha)).ln())/(D('.5')-alpha)
    + (D(8)/3).ln()*epsilon*106) + end
upper_switch = D('.5')*D('1.00005')*(1+e2)*(
    2*g_hi/(D('.5')-alpha)+3*epsilon*106)*(1+width)*D('.363084') + end

# L3=log X3 and T=log x2(X3). Algebraically small positive summands
# suppressed below add less than 1e-28 to m by the bounds in the note.
K3 = D('30.62')
L3 = K3.exp()
T = L3 - 15*K3
d = D('1.478')
nu = 100 / ((d*T.ln()/2).exp()*(d*T.ln())**2)
vprime = (4*T.ln()-nu*T).exp()/(1-nu)
m = 39*(vprime*(1+1/((1-6/T)*L3))+3/L3)
assert D('1.22832e-8') < m < m+D('1e-28') < D('1.22833e-8')
h = (1+width).ln()
bilin = (1+width)*(m+D('1e-28'))*(D('27.5')+27*h/L)/(
    2*h*(2*D('.66')/g_hi)) + end
assert m_chain < D('.02170')
assert lower_a > D('7.81434')
assert upper_b < D('6.496369')
assert upper_switch < D('1.316851')
assert bilin < D('.000571')
print("A lower, half B upper, half switch main upper, half switch error upper")
print(lower_a, upper_b, upper_switch, bilin, sep='\n')
print("large-modulus net lower", lower_a-upper_b-upper_switch-bilin-end)
