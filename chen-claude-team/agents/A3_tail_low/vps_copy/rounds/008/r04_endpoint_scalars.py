"""Independent ordinary and switched main masses for all seven positive enclosures."""
from decimal import Decimal as D, ROUND_CEILING
from functools import lru_cache
from r04_endpoints import bins, shell, terms, a,b,delta,ell
E=D('1.781073');Elo=D('1.781072');eps=D('.000047127')
qcut=D('.22');N=2048;fine=4096
U=D('.74');T=D(1000)
rho=(T+1)/(T+2)
def rc(s):
    return min(1,(2-s).exp())*(min(1,3/s) if s>=3 else 1)
def kernel(x):
    return (x-2).ln()/(x-1)
J=[D(0)];upper=[D(0)]
for i in range(2*fine):
    J.append(J[-1]+kernel(3+D(i)/fine)/fine)
    upper.append(upper[-1]+kernel(3+D(i+1)/fine)/fine)
def upper_F(x):
    k=max(0,int(((x-3)*fine+D('1e-20')).to_integral_value(rounding=ROUND_CEILING)))
    return 2*E*(1+upper[k])/x
def f_lower(x):
    dx=(x-4)/fine
    total=sum(dx*J[max(0,int(j*dx*fine-D('1e-20')))]/(3+(j+1)*dx) for j in range(fine))
    return 2*Elo*((x-1).ln()+total)/x
def integrate(left,right,f):
    dx=(right-left)/N
    return sum(dx*f(left+i*dx,left+(i+1)*dx) for i in range(N))
@lru_cache(None)
def ros(t):
    g=lambda x:upper_F((t-x)/a)+106*eps*rc((t-x)/a)
    return integrate(a,qcut,lambda x,y:g(y)/x),g(qcut)
switch_prior=[]
for left,right in ((a,b),(b,D(1)/3)):
    integ=integrate(left,right,lambda x,y:((1-x-max(x,b))/max(x,b)).ln()/(x*(1-x)))
    switch_prior.append((integ,(right/left).ln()))
t1=D('.474'); s=t1/a
zero=(f_lower(s)-108*eps*rc(s))/a
def test(l,r,ts0,t0,guard0,two,unused,tax0):
    L,R,ts,t,guard,tax=map(D,(l,r,ts0,t0,guard0,tax0))
    gain=D('1.26')/R
    wmax=(ts-qcut)/2
    def w(x):
        u=(ts-x)/2
        er=(u+guard/L)*(u/a).ln()-(u-a) if u>a else 0
        fin=(max(0,wmax-a)+guard/L)/(a*L)**2
        return u+gain-(1+D('1e-12'))*(er+fin)
    z=1+D('1e-8') if L<800 else 1+D('1e-10')
    old,leftcap=ros(D('.484') if l==650 else D('.474'))
    nw=integrate(qcut,b,lambda x,y:E/(x*w(y)))
    one=(z/a*(old+2*leftcap/L**2)+nw+2*E/(L**2*w(b)))/(2*(1-D('1e-15')))
    mass=[]
    for integ,rat in switch_prior:
        C=integ+D(2)/L**2+(rat+D(2)/L**2)*(24*ell/L+D(8)/L**2)
        mass.append((1+delta)*(rho+4/L+delta/((1+delta)*(T+2))+D('1e-12'))*2*E*C/(t+2*gain))
    if guard<5:
        # The uniform error bound replaces the pointwise possibly smaller convolution estimate.
        inv=integrate(qcut,b,lambda x,y:1/(x*w(y)**2))+2/(L*w(b))**2
        aq=D('1.675')*(1+D('.00458'))**2/(2*U)*((ts-D('.5'))*L).exp()*inv
    else:
        aq=D('1.675')*D('2.17')**2*D('.47')*E**2/(2*U*w(b)**2)*((ts-D('.5'))*L).exp()*((b/qcut).ln()+2/L**2)
    f,_=shell(L,R,t,guard,two);m,o=terms(L,t,two)
    main=(rho-D('1e-12'))*(2-z)*zero-rho*one
    net=main-mass[0]/2-mass[1]-aq-m*f-o-tax-D('1.01e-6')
    print(l,r,'ordinary difference, switch, AP, rectangle, tax, net',*(f'{v:.12g}' for v in (main,mass[0]/2+mass[1],aq,m*f+o,tax,net)),flush=True)
    assert net>D('.007')
if __name__=='__main__':
    for row in bins:test(*row)
