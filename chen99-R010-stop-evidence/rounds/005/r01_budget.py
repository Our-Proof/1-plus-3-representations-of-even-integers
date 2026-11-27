"""Three independent levels; outward endpoint quadrature with rational decimal constants."""
from decimal import Decimal as D, getcontext
getcontext().prec=48

def ui(f,a,b,n=256):
    h=(b-a)/n
    return h*sum(f(a+i*h) for i in range(1,n+1))

def budget(L,T,levels,eta,epsilon,betas,delta=D('.00007'),gain=True,first=7):
    L=D(L)
    eps=D(epsilon)
    v=D('1e-10')
    qr,qs={3:(3,25),5:(15,49),7:(165,169)}[first]
    costs=[D(qr).ln()-D(qs).ln()+(D(k)/16-int(gain))*D(T).ln() for k in levels]
    alphas=[(c+D(beta)*L.ln()+D('.001'))/L for c,beta in zip(costs,betas)]
    ts=[D('.5')-a for a in alphas]
    a,b,c=ts
    s=8*a
    gl,gu=D('1.781072'),D('1.781073')
    xh=3*(2-s).exp()/s
    low=2*gl*(s-1).ln()/s-108*eps*xh
    up=2*gu/s*(1+ui(lambda x:(x-2).ln()/(x-1),D(3),s))+106*eps*xh
    e0,e1,e2,e3=map(D,eta)
    M0=8*(1-v)*((1+e0)*low-(e0+e1)*up)
    mid=b-D('.25')
    jh=ui(lambda x:(2-8*(b-x)).exp()/x,D('.125'),mid)+(1/(3*mid)).ln()
    J=gu/(4*b)*(6*(3-8*alphas[1])/(3-18*alphas[1])).ln()
    sup=2*gu/(8*(b-1/D(3)))+106*eps
    M1=4*(1+e2)*(1+2/L)*(1+v)/(1-D('1e-15'))*(J+106*eps*jh+2*sup/L**2)
    ell=(1+delta).ln()
    M2=(1+e3)*(1+v)/2*(2*gu/c+318*eps)*(1+delta)*(1+4/L)*(D('.363084')+2/L**2+((D(8)/3).ln()+2/L**2)*(6*ell/L+8/L**2))
    AP=(D('.186')*(L**(3-D(betas[0])))+D('.093')*L**(3-D(betas[1])))/D('.74')
    R=36*(1+delta).sqrt()/(D('.74')*ell)*L**(3-D(betas[2]))+13*(1+delta)*L**5*(-L/96).exp()/(D('.74')*ell)
    return alphas,[M0,M1,M2,AP,R,M0-M1-M2-AP-R-D('0.0000003')]
