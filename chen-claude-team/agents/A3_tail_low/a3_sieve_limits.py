"""A3 independent: asymptotic linear-sieve limits (Jurkat-Richert F,f) in the VPS99 normalisation.
Units: 2*Theta, Theta = U_N N / L^2, U_N = 2 C_N e^{-gamma}.
 lower(t,a)      = f(t/a)/(2a)
 upper(t,a,b)    = int_a^b F((t-u)/a) / (4 a u) du         (half-weight sum over middle primes q=N^u)
 switch(t3,a,b)  = e^gamma/(2 t3) * [ int_a^b log((1-u-b)/b)/(u(1-u)) du + 2*int_b^{1/3} log((1-2u)/u)/(u(1-u)) du ]
Pure stdlib, float64, step h (default 1e-4), trapezoid/Simpson; accuracy ~1e-7 which is enough for a sanity ceiling.
usage: python a3_sieve_limits.py
"""
import math, sys
EG = math.exp(0.5772156649015329)
h = 1e-4
SMAX = 8.0
n = int(round(SMAX/h))
# P(s)=s F(s), Q(s)=s f(s);  P'(s)=f(s-1)=Q(s-1)/(s-1), Q'(s)=F(s-1)=P(s-1)/(s-1)
P = [0.0]*(n+1); Q = [0.0]*(n+1)
def idx(s): return int(round(s/h))
for i in range(n+1):
    s = i*h
    if s <= 3.0+1e-12: P[i] = 2*EG
    if s <= 2.0+1e-12: Q[i] = 0.0
    elif s <= 4.0+1e-12: Q[i] = 2*EG*math.log(s-1)
i3, i4, i1 = idx(3.0), idx(4.0), idx(1.0)
# integrate P beyond 3 and Q beyond 4 simultaneously (trapezoid on a fine grid; integrands known at lag 1)
for i in range(i3, n):
    s = i*h
    # P
    a0 = Q[i-i1]/(s-1); a1 = Q[i+1-i1]/(s+h-1)
    if i >= i3: P[i+1] = P[i] + 0.5*h*(a0+a1)
    if i >= i4:
        b0 = P[i-i1]/(s-1); b1 = P[i+1-i1]/(s+h-1)
        Q[i+1] = Q[i] + 0.5*h*(b0+b1)
def F(s):
    if s <= 3: return 2*EG/s
    x = s/h; i = int(x); fr = x-i
    return ((1-fr)*P[i]+fr*P[min(i+1,n)])/s
def f(s):
    if s <= 2: return 0.0
    x = s/h; i = int(x); fr = x-i
    return ((1-fr)*Q[i]+fr*Q[min(i+1,n)])/s
def simpson(g, lo, hi, m=20000):
    if m % 2: m += 1
    hh = (hi-lo)/m
    tot = g(lo)+g(hi)
    for k in range(1, m):
        tot += (4 if k % 2 else 2)*g(lo+k*hh)
    return tot*hh/3
def lower(t, a): return f(t/a)/(2*a)
def upper(t, a, b, ts=None, c=None):
    """half-weight middle-prime upper sum; optionally level ts for q>=N^c"""
    if ts is None:
        return simpson(lambda u: F((t-u)/a)/(4*a*u), a, b)
    return simpson(lambda u: F((t-u)/a)/(4*a*u), a, c) + simpson(lambda u: F((ts-u)/a)/(4*a*u), c, b)
def cint(a, b):
    half = simpson(lambda u: math.log((1-u-b)/b)/(u*(1-u)), a, b)
    full = simpson(lambda u: math.log((1-2*u)/u)/(u*(1-u)), b, 1/3) if b < 1/3 else 0.0
    return half, full
def switch(t3, a, b):
    half, full = cint(a, b)
    return EG/(2*t3)*(half+2*full)
if __name__ == '__main__':
    print('check f(4)=%.8f (exact %.8f)  F(3)=%.8f' % (f(4.0), 2*EG*math.log(3)/4, F(3.0)))
    for s in (5, 5.3333, 5.376, 6, 7): print('s=%.4f f=%.8f F=%.8f' % (s, f(s), F(s)))
    a = 0.093
    print('\nLOWER limit f(t/a)/(2a), a=.093')
    for t in (0.474, 0.48, 0.485, 0.49, 0.492, 0.494, 0.496, 0.498, 0.5):
        print('  t=%.3f  %.6f' % (t, lower(t, a)))
    print('\nUPPER half-weight limit, a=.093')
    for b in (0.326, 0.330, 0.332, 0.3332):
        for t in (0.492, 0.496, 0.5):
            print('  b=%.4f t=%.3f  %.6f   (only 2e^g/s part: %.6f)' % (b, t, upper(t, a, b), EG/(2*t)*math.log(b/(t-b)*(t-a)/a)))
    print('\nORDINARY NET limit lower-upper at t=1/2 (best conceivable for level <= sqrt N)')
    for b in (0.326, 0.330, 0.332, 0.3332):
        print('  b=%.4f  %.6f' % (b, lower(0.5, a)-upper(0.5, a, b)))
    print('\nSWITCH main limit e^g/(2 t3) * (c_half + 2 c_full)')
    for b, t3 in ((0.326, 0.436), (0.326, 0.421), (0.330, 0.418), (0.332, 0.418), (0.3332, 0.419), (0.3332, 0.5)):
        hlf, ful = cint(a, b)
        print('  b=%.4f t3=%.4f c_half=%.6f c_full=%.6f switch=%.6f' % (b, t3, hlf, ful, switch(t3, a, b)))
    print('\nTOTAL asymptotic margin at ideal level 1/2 everywhere:')
    for b in (0.326, 0.3332):
        print('  b=%.4f  %.6f' % (b, lower(0.5, a)-upper(0.5, a, b)-switch(0.5, a, b)))
