"""Scalar guards for the weighted two-sum low-conductor estimate, round 010."""
from decimal import Decimal as D,getcontext
getcontext().prec=50
L=D(260)
pi=D('3.14159265358979323846264338327950288') # lower endpoint
H=sum(D(1)/j for j in range(1,33))
delta=D('.005')
assert D('.581')/(8*pi)+D('.185')/(2*pi)+D('10.3')/L<D('.093')
assert 2*(D('.454')/(8*pi)+D('.185')/(2*pi)+D('10.3')/L)+(D(2)/L+D('2.17'))*(-D('.326')*L/2).exp()<D('.175')
assert (1+delta)*(1-H/350)/(1-2*(-L).exp())<1
assert (1+delta)/(1-2*(-L).exp())*D('.093')*(D(5)/3+2*H/L+D('1e-8'))<D('.159')
assert (-D('.141')*L*D('1.5')).exp()+(D(2)/L+D('2.17'))*(-D('.326')*L/2).exp()/D('.093') < D('1e-9')
assert 2*D('.093')+(D(2)/L+D('2.17'))*(-D('.185')*L/2).exp()<D('.187')
assert D('.187')**2*L**2*(-D('.12')*L).exp()+D('.187')*L*(-D('.11')*L).exp()<D('1e-9')
assert D('.187')**2*L**2*(-D('.163')*L).exp()+((D('.187')*L)**2/2+D('.5'))*(-D('.663')*L/4).exp()<D('1e-9')
assert D('1.26')*D('2')*D('.160')*D('.175')<D('.071') # 1.26 > original 1.256
print('low-conductor guards pass')
# Ordinary Selberg excluded-prime count improved to log x >=24.2.
l=D('24.2')
assert 1+1/(l-4)+(-l/2).exp()*(D('2.512')+l*l/(8*pi)+l/(4*pi))<D('1.05')
print('ordinary 1.05 prime count passes')

# One further integration by parts lowers the guard again.
l=D('22.6')
assert 1+1/l+2/(l*(l-6))+(-l/2).exp()*(D('2.512')+l*l/(8*pi)+l/(4*pi))<D('1.05')
print('lower ordinary 1.05 prime count passes')
# The same polynomial decomposition reaches 250 with wider Lee coefficients.
L=D(250)
assert D('.581')/(8*pi)+D('.185')/(2*pi)+D('10.3')/L<D('.095')
assert 2*(D('.454')/(8*pi)+D('.185')/(2*pi)+D('10.3')/L)+(D(2)/L+D('2.17'))*(-D('.326')*L/2).exp()<D('.179')
assert (1+delta)*(1-H/350)/(1-2*(-L).exp())<1
assert (1+delta)/(1-2*(-L).exp())*D('.095')*(D(5)/3+2*H/L+D('1e-8'))<D('.163')
assert (-D('.141')*L*D('1.5')).exp()+(D(2)/L+D('2.17'))*(-D('.326')*L/2).exp()/D('.095')<D('1e-9')
assert 2*D('.095')+(D(2)/L+D('2.17'))*(-D('.185')*L/2).exp()<D('.191')
assert D('.191')**2*L**2*(-D('.12')*L).exp()+D('.191')*L*(-D('.11')*L).exp()<D('1e-9')
assert D('.191')**2*L**2*(-D('.163')*L).exp()+((D('.191')*L)**2/2+D('.5'))*(-D('.663')*L/4).exp()<D('1e-9')
assert D('2.512')*D('.179')*D('.164')<D('.074')
print('low-conductor guards pass down to 250 with .074')
# Slightly wider constants reach log N=240.
L=D(240)
assert D('.581')/(8*pi)+D('.185')/(2*pi)+D('10.3')/L<D('.097')
assert 2*(D('.454')/(8*pi)+D('.185')/(2*pi)+D('10.3')/L)+(D(2)/L+D('2.17'))*(-D('.326')*L/2).exp()<D('.182')
assert (1+delta)*(1-H/350)/(1-2*(-L).exp())<1
assert (1+delta)/(1-2*(-L).exp())*D('.097')*(D(5)/3+2*H/L+D('1e-8'))<D('.166')
assert (-D('.141')*L*D('1.5')).exp()+(D(2)/L+D('2.17'))*(-D('.326')*L/2).exp()/D('.097')<D('1e-9')
assert 2*D('.097')+(D(2)/L+D('2.17'))*(-D('.185')*L/2).exp()<D('.195')
assert D('.195')**2*L**2*(-D('.12')*L).exp()+D('.195')*L*(-D('.11')*L).exp()<D('1e-9')
assert D('.195')**2*L**2*(-D('.163')*L).exp()+((D('.195')*L)**2/2+D('.5'))*(-D('.663')*L/4).exp()<D('1e-9')
assert D('2.512')*D('.182')*D('.167')<D('.077')
print('low-conductor guards pass down to 240 with .077')
assert D('2.512')*D('.182')*D('.195')<D('.09') # half-weight W>N^.38; actual k<=.185
l=D('18.6')
assert l/2>D(599).ln()
C=1+1/l+2/(l*(l-6))+(-l/2).exp()*(D('2.512')+l*l/(8*pi)+l/(4*pi))
print('explicit ordinary pi bound at log x=18.6:',C)
# 230 guard with a separate (larger) half-weight late-W cost.
L=D(230)
assert D('.581')/(8*pi)+D('.185')/(2*pi)+D('10.3')/L<D('.099')
assert 2*(D('.454')/(8*pi)+D('.185')/(2*pi)+D('10.3')/L)+(D(2)/L+D('2.17'))*(-D('.326')*L/2).exp()<D('.186')
assert (1+delta)*(1-H/350)/(1-2*(-L).exp())<1
assert (1+delta)/(1-2*(-L).exp())*D('.099')*(D(5)/3+2*H/L+D('1e-8'))<D('.170')
assert (-D('.141')*L*D('1.5')).exp()+(D(2)/L+D('2.17'))*(-D('.326')*L/2).exp()/D('.099')<D('1e-9')
assert 2*D('.099')+(D(2)/L+D('2.17'))*(-D('.185')*L/2).exp()<D('.199')
assert D('.199')**2*L**2*(-D('.12')*L).exp()+D('.199')*L*(-D('.11')*L).exp()<D('1e-8')
assert D('.199')**2*L**2*(-D('.163')*L).exp()+((D('.199')*L)**2/2+D('.5'))*(-D('.663')*L/4).exp()<D('1e-8')
assert D('2.512')*D('.186')*D('.171')<D('.081')
assert D('2.512')*D('.186')*D('.199')<D('.094')
print('low-conductor guards pass down to 230 with .081 (late half .094)')
# Geometric width may be doubled; place short h layer amplitude into common product.
wide=D('.01')
for L,J,short,whole,long_tail,main_cap,tail_cap in (
 (D(240),D('.097'),D('.182'),D('.168'),D('.195'),D('.077'),D('.091')),
 (D(230),D('.099'),D('.186'),D('.172'),D('.199'),D('.081'),D('.095')),
):
    assert (1+wide)*(1-H/350)/(1-2*(-L).exp())<1
    assert (1+wide)/(1-2*(-L).exp())*J*(D(5)/3+2*H/L+D('1e-8'))<whole-D('.001')
    assert D('2.512')*short*whole<main_cap
    assert D('2.512')*short*long_tail*(1+wide)<tail_cap
print('doubled width .01 fits low-conductor caps at 240 and 230')
# Same separated short/long reflection through log N=220.
L=D(220);J=D('.101');short=D('.191');late=D('.203');whole=D('.175')
assert D('.581')/(8*pi)+D('.185')/(2*pi)+D('10.3')/L<J
assert 2*(D('.454')/(8*pi)+D('.185')/(2*pi)+D('10.3')/L)+(D(2)/L+D('2.17'))*(-D('.326')*L/2).exp()<short
assert (1+wide)*(1-H/350)/(1-2*(-L).exp())<1
assert (1+wide)/(1-2*(-L).exp())*J*(D(5)/3+2*H/L+D('1e-8'))<whole-D('.001')
assert (-D('.141')*L*D('1.5')).exp()+(D(2)/L+D('2.17'))*(-D('.326')*L/2).exp()/J< D('1e-9')
assert 2*J+(D(2)/L+D('2.17'))*(-D('.185')*L/2).exp()<late
assert late**2*L**2*(-D('.12')*L).exp()+late*L*(-D('.11')*L).exp()<D('1e-7')
assert late**2*L**2*(-D('.163')*L).exp()+((late*L)**2/2+D('.5'))*(-D('.663')*L/4).exp()<D('1e-7')
assert D('2.512')*short*whole<D('.085')
assert D('2.512')*short*late*(1+wide)<D('.100')
print('doubled width .01 fits low-conductor .085/.100 at 220')
# Wider 0.015 geometry on 220 <= L <= 230.
L=D(220);widest=D('.015');ell=(1+widest).ln()
assert (1+widest)*(1-H/230)/(1-2*(-L).exp())<1
assert (1+widest)/(1-2*(-L).exp())*D('.101')*(D(5)/3+2*H/L+D('1e-8'))<D('.175')
assert D('2.512')*D('.191')*D('.176')<D('.085')
assert D('2.512')*D('.191')*D('.203')*(1+widest)<D('.100')
assert D('.4535')+ell/L<D('.454')
assert (1+widest)**2/(D(1)/3-ell/L)<D('3.1')
assert 1/D('.326')+1/(D(1)/3-ell/L)<D('6.2')
print('width .015 guard on 220--230 passes')
