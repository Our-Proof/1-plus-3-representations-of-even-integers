"""Variable presieving with z=N^0.098 and an explicit one-sided quadrature."""
from decimal import Decimal as D, getcontext, ROUND_CEILING
from functools import lru_cache
getcontext().prec=48
n=2048
A=D('.098')
B=1/D(3)
g=D('1.781073')
u=D('.74')
delta=D('.0001')
ell=(1+delta).ln()
v=D('1e-10')

@lru_cache(None)
def table():
    F=[D(0)]
    for i in range(1,2*n+1):
        x=3+D(i)/n
        F.append(F[-1]+(x-2).ln()/((x-1)*n))
    width=(B-A)/n
    mesh=[A+i*width for i in range(n+1)]
    cbar=sum(width*(2-3*x).ln()/(x*(1-x)) for x in mesh[:-1])
    return F,width,mesh,cbar

def F(s):
    i=max(0,int(((s-3)*n).to_integral_value(rounding=ROUND_CEILING)))
    return 2*g*(1+table()[0][i])/s

def budget(L,T,levels,gaps,eps,first=3,betas=('6','3.45','5.5'),first_alpha=D('.05'),ap_density=D('.500001'),support_count=None):
    L=D(L);eps=D(eps)
    rq={3:D(3)/25,7:D(165)/169}[first]
    alpha=[(rq.ln()+(D(k)/16-1)*D(T).ln()+D(h)*L.ln()+D('.001'))/L for k,h in zip(levels,betas)]
    if first_alpha is not None:
        assert alpha[0]<first_alpha
        alpha[0]=first_alpha
    t1,t2,t3=[D('.5')-a for a in alpha]
    e0,e1,e2,e3=map(D,gaps)
    s=t1/A
    assert 4<s<5 and (t2-A)/A<4 and (t2-B)/A>1
    h0=3*(2-s).exp()/s
    low=2*D('1.781072')*(s-1).ln()/s-108*eps*h0
    up=F(s)+106*eps*h0
    M0=(1-v)/A*((1+e0)*low-(e0+e1)*up)
    _,w,mesh,cbar=table()
    def correction(s):
        if s<=2: return D(1)
        if s<=3: return (2-s).exp()
        return 3*(2-s).exp()/s
    def weighted(x):
        s=(t2-x)/A
        return F(s)+106*eps*correction(s)
    I=w*sum(weighted(x)/lo for lo,x in zip(mesh,mesh[1:]))
    sup=F((t2-B)/A)+106*eps
    M1=(1+e2)*(1+2/L)*(1+v)/(1-D('1e-15'))/(2*A)*(I+2*sup/L**2)
    M2=(1+e3)*(1+v)/2*(2*g/t3+318*eps)*(1+delta)*(1+4/L)*(cbar+2/L**2+((B/A).ln()+2/L**2)*(6*ell/L+8/L**2))
    AP=ap_density*D('.19')/u*(L**(3-D(betas[0]))+L**(3-D(betas[1]))/2)
    if support_count is not None:
        assert (D('.5')-alpha[1])*L-D(T).ln()>1700
        AP=ap_density*D('.19')/u*L**(3-D(betas[0]))
        AP+=D('.19')*D('.082')*D(support_count)/(2*u*T)*L**3*(-alpha[1]*L).exp()
    R=36*(1+delta).sqrt()/(u*ell)*L**(3-D(betas[2]))+13*(1+delta)*L**5*(-A*L/6).exp()/(u*ell)
    # The four remaining exponential and numerical errors are below this.
    return alpha,(M0,M1,M2,AP,R,M0-M1-M2-AP-R-D('.0000003'))


if __name__=='__main__':
    gaps=[D(x)/(1<<58) for x in
          (33467983575835,33133577174148,1451170582902130,538539782748017)]
    alpha,terms=budget(4600,1500000,(94,72,78),gaps,'.000047127',
                       betas=('6','3.36','5.4'))
    print('alpha',*alpha)
    print('M0, M1, M2, AP, R, margin',*terms)
    assert terms[-1]>D('.00129')
    alpha,terms=budget(4000,1500000,(94,72,78),gaps,'.000047127',
                       betas=('6','1.91','5.4'),support_count=64207011588780900912692)
    print('4000 support-count margin',terms[-1])
    assert terms[-1]>D('.0011')
