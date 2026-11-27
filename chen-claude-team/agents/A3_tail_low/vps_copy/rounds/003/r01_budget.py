"""Outward rational sieve budgets; the AP and chain estimates are inputs."""
from fractions import Fraction as F
from math import factorial

def q(x):
    return F(str(x))

def log_bounds(x):
    w = (x - 1) / (x + 1)
    assert 0 <= w < 1
    n = 85
    lower = 2 * sum(w**k / k for k in range(1, 2*n, 2))
    tail = 2 * w**(2*n+1) / ((2*n+1) * (1-w*w))
    return lower, lower + tail

def exp_under(x, n=16):
    return sum(x**j / factorial(j) for j in range(n+1))

def outward(x, upper, digits=8):
    scale = 10**digits
    integer = -((-x * scale).__floor__()) if upper else (x*scale).__floor__()
    return f"{integer // scale}.{integer % scale:0{digits}d}"

# Uniform AP/chain inputs from Wang, Lemmas 5.3, 6.1, 8.1 (not proved here).
L = q('5.20e12')
Eminus, Eplus = q('1.78107241'), q('1.78107243') # exp(gamma)
D = q('.74112') # lower bound for 2 exp(-gamma) C_tw
b1, b2, chain, a = F(1,57), F(1,45), F(49,2565), q('7.24e-18')
eps, C1, C2 = q('3.1e-6'), 106, 107
slack = q('1e-20')
log6 = log_bounds(F(6))[1]
log83 = log_bounds(F(8,3))[1]
assert exp_under(q('1.9995')) > q('7.38')
# For 3.9995 < s <= 4, e^2 h(s) = 3 e^(2-s)/s < .102.
h_scaled = q('.102')
assert 3 / (q('7.38')*q('3.9995')) < h_scaled
# The integral used by F(s) is at most its value at s=4. After t=(u-1)/(u+1)
# it is the integral of 2 atanh(t)/(1-t). Majorize atanh(t) by
# t + t^3/3 + t^5/[5(1-t^2)] and 1/(1-t) by eight terms and its tail.
w = F(1,3)
integral = F(0)
for n in range(8):
    for power, coeff in [(1,F(1)),(3,F(1,3)),(5,1/(5*(1-w*w)))]:
        integral += 2*coeff*w**(n+power+1)/(n+power+1)
integral += 2*(w/(1-w*w))*w**9/(9*(1-w))

def budgets(alpha):
    smin = 4 - 8*alpha - q('0.000000001')
    base = q('3.9999') if alpha <= q('1e-5') else q('3.9995')
    assert smin > base
    Fup = 2 * Eplus / base * (1 + integral)
    # f(s) increasing on [smin,4]: s/(s-1) > 4/3 > log(3).
    f = 2 * Eminus * log_bounds(smin-1)[0] / smin
    m = max(1-f, Fup-1)
    es = eps*C2*h_scaled
    small44 = 8*(1-slack)*(f-es) - q('.261')/(D*L)
    bracket = f-b1*(1-f)-(1+b1)*es-(chain+a)*(m+es)-a-2*slack
    assert bracket>0
    large44 = 8*bracket-q('8.14e-26')*73/(D*L)
    k = 8*(F(1,6)-alpha)
    assert 1 < k < 2
    G = 2*Eplus/k+eps*C1
    assert G<3
    # exp(-L/8), E from (7.27), and terms O(K/L^2) absorbed below.
    l1 = q('1e-24')
    l2 = (1+slack)*(Eplus/4*((log6+log_bounds((3-8*alpha)/(3-18*alpha))[1])/(F(1,2)-alpha)+512/(k*L**2))+(log83+64/L**2)*eps*C1)
    core50 = q('8.0004')*(1+slack)*(l1+l2)
    small50 = core50 + q('.14343')/D
    large50 = (1+b1)*core50 + q('4.48e-26')/D
    switchpref = q('1.00005')*(1+b2)*(1+slack)*(1+q('.0001')+9/L)*(q('.363084')+q('1e-14'))
    main51 = switchpref*(2*Eplus/(F(1,2)-alpha)+3*eps*C1)
    C51 = main51 + q('.000260')
    tail = q('1e-90')
    return dict(f=f, m=m, lower44s=small44, lower44l=large44,
                upper50s=small50, upper50l=large50,
                upper51main=main51, upper51=C51,
                lowerS=small44-(small50+C51)/2-tail,
                lowerL=large44-(large50+C51)/2-tail)

for K,alpha in [('32.7',q('1e-5')),('34',q('2e-6')),('31',q('0.000035')),('30.8',q('0.000043'))]:
    print('K=', K)
    for key,value in budgets(alpha).items():
        print(key, outward(value,key.startswith('upper') or key=='m'))
