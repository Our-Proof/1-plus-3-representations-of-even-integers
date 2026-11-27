"""Shell and scalar replay with opposite endpoints in every shell quotient."""
from decimal import Decimal as D, getcontext
from math import factorial, isqrt
getcontext().prec=46
p1000=[i for i in range(3,1001,2) if all(i%d for d in range(2,isqrt(i)+1))]
ln2=D(2).ln()
a,b,c,delta=map(D,('.093','.314','.205','.001'))
ell=(1+delta).ln()
bins=(
 (650,700,'.488','.454','1.6',True,'.12311732','.11016852'),
 (700,750,'.489','.458','1.6',True,'.06605270','.05288084'),
 (750,800,'.4895','.454','1.6',False,'.05694490','.04486823'),
 (800,850,'.4902','.4567','1.6',False,'.07739016','.03678609'),
 (850,900,'.492','.458','1.6',False,'.08233981','.06020216'),
 (900,950,'.492','.460','1.6',False,'.10500039','.08070501'),
 (950,1000,'.4885','.4605','5',False,'.06910719','.05896911'),
)
def shell(lo,hi,t,guard,colours,extended=False):
    factor=D('9.354')*((1+t)*hi/(998*D(1000).ln())).exp()/(t*lo/2)**2
    frac=(D(2)/3)*(3+D(3)/8*(ln2+t*hi))**D('1.5')/D(6).sqrt()
    frac*=D(40320).sqrt()/(8+D(4)/9*(ln2+t*lo))**4
    v0=ln2+D(".205")*lo
    cross2=(D(2)/3)*(3+D(3)/8*v0)**D("1.5")/D(6).sqrt()*D(40320).sqrt()/(8+D(4)/9*v0)**4
    cross34=(D(2)/3)*(-5*v0/72).exp()*(2+D(3)/8*v0)/D(2).sqrt()*D(5040).sqrt()/(7+D(4)/9*v0)**D("3.5")
    admissible=max(cross2,cross34) if extended else D(1)
    h=D(2)**-60
    choices=[]
    for j in range(60):
        cap=1<<(j+1); u=(j+1)*ln2
        maxval=(guard+u/2)**2; g=1; sg=D(1)
        for p in p1000:
            g*=p
            if g>cap:break
            sg*=D(p-1)/(p-2)
            maxval=max(maxval,sg*(guard+(u-D(g).ln())/2)**2)
        cost=min(D(1),factor*maxval)
        if colours and j<(32 if extended else 12):
            # Odd differences bound by the integral over a length-two mesh.
            F=guard+u/2; A=guard*guard+guard+D('.5')
            coeff=factor*(F*F+(cap*A-F*F-F-D('.5'))/2)
            if coeff*admissible<=1 and coeff*frac<cost:
                cost=coeff*frac; choices.append(j)
        h+=D(2)**(-j-1)*cost
    return h+D('1e-38'),choices
def terms(L,t,colours,large_prime=b,restore=False):
    b=large_prime
    g=D(4)/9;h=t*L; seed=D('2.05')
    outer=seed*(1+3*h/2+3*h*h/8+h**3/48)
    ranges=(((1-a)/2,D('.5')),((1-b)/2,D(1)))
    def series(k):
        k=D(k)
        if not k:return sum(w*(1+(z-b)*L/ell) for z,w in ranges)
        if k<0:return D('1.5')*(k*b*L).exp()/(1-(k*ell).exp())
        return sum(w*(k*(z*L+ell)).exp() for z,w in ranges)/(1-(-k*ell).exp())
    x8=g*(ln2+h)+8;x7=x8-1;cut=g*(ln2+c*L)+7
    scale=(1+delta)*L*L/D('.74');tau=6*delta.sqrt()/L
    A=scale*tau/D(40320).sqrt();B=scale*tau/D(5040).sqrt()
    m1=A*series(0)*24*seed*x8**4*((t-D('.5'))*L).exp()
    m2=A*series('-.5')*6*(x8+g*ln2)**5*outer/(5*g*ln2)
    m3=B*series('.5')*6*D(2)**g*x7**D('3.5')*min(outer,D(37) if colours else outer)*((g*t-D('.5'))*L).exp()/(1-D(2)**-g)
    m4=B*series(0)*3*D(2)**g*outer*cut**D('3.5')*(-5*c*L/9).exp()/(1-D(2)**(-D(5)/9)*(1+g*ln2/cut)**D('3.5'))
    m5=scale*series('-.25')*L**2*outer*(1+c*L)**2*((c-D('.25'))*L).exp()
    m6=scale*series(0)*2*outer*h/(a*L if restore else ln2)*(-a*L).exp()
    return m1,m2+m3+m4+m5+m6
if __name__=='__main__':
    for l,r,ts,t0,G,col,pre,tax in bins:
        L,R,t,guard=map(D,(l,r,t0,G))
        f0,j0=shell(L,L,t,guard,col)
        f1,j1=shell(L,R,t,guard,col)
        m,o=terms(L,t,col)
        cost0=m*f0+o;cost1=m*f1+o
        cap=D(pre)-(cost1-cost0)-D(tax)-D('1e-9')
        print(l,r,*(f'{v:.12g}' for v in (f0,f1,cost0,cost1,cap)),j0,j1,flush=True)
        assert cap>0
