from mpmath import mp, mpf, zeta, diff, log, pi, quad, sqrt, inf
mp.dps=30
for al in (mpf('0.7'),mpf(1),mpf('1.35')):
    s=mpf('0.5')+al
    D=-diff(zeta,s)/zeta(s)
    print('alpha',al,'-zeta/zeta',D,'G=',2*D+1/(3*s**2)-log(mpf('6.28')))
f0=lambda t: 1/sqrt((t*t+mpf(9)/4)*(t*t+mpf(25)/4))
print('moments', quad(f0,[0,inf]), quad(lambda t:f0(t)*log(4+t),[0,inf]), quad(lambda t:f0(t)*log(4+t)**2,[0,inf]))
