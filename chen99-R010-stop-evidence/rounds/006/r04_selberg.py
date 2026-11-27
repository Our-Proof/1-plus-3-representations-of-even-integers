"""Directed main terms for full and split Selberg upper weights on A_q."""
from pathlib import Path
import sys
from math import isqrt
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'005'))
from r03_higher import D,Q,d,low,high,upper_eg

def finite_bound():
    size=10000
    sieve=list(range(size+1))
    for p in range(2,isqrt(size)+1):
        if sieve[p]==p:
            for n in range(p*p,size+1,p):
                if sieve[n]==n: sieve[n]=p
    G=D(0)
    euler=D(1)+D(2).sqrt().sqrt()/2
    for n in range(1,size+1):
        v=n;den=1
        while v>1:
            p=sieve[v]; v//=p
            if p==2 or v%p==0:
                den=0;break
            den*=p-2
        if den: G+=1/D(den)
        assert G<D('.74')*(D(n).ln()+5)-D('1e-20')
        if 2<n<=1000 and sieve[n]==n:
            r=D(n).sqrt().sqrt()+D('1e-25')
            euler*=1+(2*r+r*r)/(n*(n-2))
    assert euler<D('8.45') and euler*D('.079').exp()<10
    print('weighted Euler product through 1000:', euler)

def budget(L0, a, alpha1, alpha3, t2, cut, sparse=False):
    a,b,cut=Q(a),Q(1,3),Q(cut)
    t1,t3=Q(1,2)-Q(alpha1),Q(1,2)-Q(alpha3)
    t2=Q(t2);L=D(L0);U=D('.74');eta=D('.000392');eps=1/D(41219);v=D('1e-10')
    tol=D('1e-9');delta=D('.001' if sparse else '.0001');ell=(1+delta).ln()
    beta1,beta3=(D(2),D(4)) if sparse else (D('3.5'),D(6))
    c=(D(165)/169).ln()+D(71)/16*D(5000000).ln()
    assert min(d(Q(alpha1))*L-beta1*L.ln()-c,
               (D('.5')-d(t2))*L-D('3.5')*L.ln(),
               d(Q(alpha3))*L-beta3*L.ln()-c)>0
    s=t1/a; corr=3*(2-d(s)).exp()/d(s)
    m0=(1-v)/d(a)*((1+eta)*(low(s)-108*eps*corr)-2*eta*(high(s,s)+106*eps*corr))-tol
    steps=2048; numerator_old=D(0); numerator_new=D(0); triple=D(0)
    lz=d(a)*L
    wmax=d((t2-cut)/2)
    finite=(max(D(0),wmax-d(a))+5/L)/lz**2
    assert wmax/d(a)<D('2.3')
    def sel(x):
        w=d((t2-x)/2)
        excess=(w+5/L)*(w/d(a)).ln()-(w-d(a)) if w>d(a) else D(0)
        return upper_eg/(w-(1+D('1e-12'))*(excess+finite))
    def correction(x):
        s=d(x)
        return D(1) if s<=2 else ((2-s).exp() if s<=3 else 3*(2-s).exp()/s)
    for j in range(steps):
        x=a+(b-a)*j/steps
        triple+=d((b-a)/steps/(x*(1-x)))*d(2-3*x).ln()
        if cut>a:
            x=a+(cut-a)*j/steps; y=x+(cut-a)/steps
            ss=(t1-y)/a
            numerator_old+=d((y-x)/x)*(high(ss,(t1-x)/a)+106*eps*correction(ss))
        x=cut+(b-cut)*j/steps;y=x+(b-cut)/steps
        numerator_new+=d((y-x)/x)*sel(y)
    J=d(b/a).ln()
    old= D(0)
    if cut>a:
        k=(t1-cut)/a
        old=(1+eta)*(1+v)/d(a)*(numerator_old+2*(high(k,k)+106*eps)/L**2)
    new=numerator_new+2*sel(b)/L**2
    m1=(1+2/L)/(2*(1-D('1e-12')))*(old+new)+tol
    m2=(1+eta)*(1+v)/2*(2*upper_eg/d(t3)+106*eps/d(b))*(1+delta)*(1+4/L)*(triple+2/L**2+(J+2/L**2)*(6*ell/L+8/L**2))+tol
    ap=D('.195')/(U*L.sqrt())*(1+(int(cut>a)+d(b/cut).ln()+2/L**2)/2)
    # r06 legacy high term and r04 Lee low-conductor fix, with broad constants.
    rect=36*(1+delta).sqrt()/(U*ell*L**3)+13*(1+delta)*L**5*(-lz/4).exp()/(U*ell)
    if sparse:
        assert D('.08')<=d(a)<=D('.10') and L>=2000 and L<=3200
        ap=D('.195')/U*(D('1.5')*D('.03642')/992601*3200 + (d(b/cut).ln()+2/L**2)/(2*L.sqrt()))
        rect=D('.000035469')
    net=m0-m1-m2-ap-rect-D('3e-7')
    print(L0, 'cut', cut, 'M0 M1 M2 AP rect net',*(format(x,'.10f') for x in (m0,m1,m2,ap,rect,net)))
    return net

if __name__=='__main__':
    finite_bound()
    assert budget(12000,'.101','.0085','.0105','.4972','.101')>0
    assert budget(3200,'.091','.0303','.0366','.4911','.217')>0
    assert budget(2800,'.091','.03012','.03579','.49007','.219',sparse=True)>D('.022')
