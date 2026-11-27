"""Independent monotone quadrature for the mixed two-switch Selberg bounds."""
from decimal import Decimal as D, getcontext, ROUND_FLOOR, ROUND_CEILING
from math import isqrt, factorial
getcontext().prec=46
lo,hi=D('1.78107241798'),D('1.78107241801')
mesh=2048
step=D(1)/mesh
floor=lambda x:int(x.to_integral_value(rounding=ROUND_FLOOR))
ceil=lambda x:int(x.to_integral_value(rounding=ROUND_CEILING))
def kernel(x):
    return (x-2).ln()/(x-1)
Lprefix=[D(0)]
Uprefix=[D(0)]
for j in range(2*mesh):
    x=3+j*step
    Lprefix.append(Lprefix[-1]+step*kernel(x))
    Uprefix.append(Uprefix[-1]+step*kernel(x+step))

def upperF(x,y):
    return 2*hi/x*(1+Uprefix[max(0,ceil((y-3)*mesh))])

def lowerf(x):
    end=max(0,floor((x-4)*mesh))
    extra=sum(step*Lprefix[i]/(3+(i+1)*step) for i in range(end))
    return 2*lo*((x-1).ln()+extra)/x

def budget(Ls,short):
    L=D(Ls);a=D('.093');b=D('.314');cut=D('.217');third=1/D(3)
    depths=('.45173','.46892','.48743','.46957') if short else ('.45394','.47036','.48795','.47083')
    t1,t2,ts,t3=map(D,depths)
    eta,neg,em=[D(i)/(1<<58) for i in [33467983575835,33133577174148,1451170582902130]]
    eps=D('.000047127');v=D('1e-10');delta=D('.001');h=(1+delta).ln()
    g=D('1.26')/2100 if short else D(0)
    corr=lambda x: D(1) if x<=2 else ((2-x).exp() if x<=3 else 3*(2-x).exp()/x)
    s=t1/a
    m0=(1+1/D(2100)-v if short else 1)*(1-v)/a*((1+eta)*(lowerf(s)-108*eps*corr(s))-(eta+neg)*(upperF(s,s)+106*eps*corr(s)))
    fixed=((ts-cut)/2-a+5/L)/(a*L)**2
    def sel(x):
        w=(ts-x)/2
        penalty=(w+5/L)*(w/a).ln()-(w-a) if w>a else D(0)
        return hi/(w+g-(1+D('1e-12'))*(fixed+penalty))
    def nodes(l,r,count=2048):
        d=(r-l)/count
        for i in range(count):
            yield l+i*d,l+(i+1)*d
    weighted=D(0)
    for l,r in nodes(a,cut):
        slo,shi=(t2-r)/a,(t2-l)/a
        weighted+=(r/l).ln()*(upperF(slo,shi)+106*eps*corr(slo))
    k=(t2-cut)/a
    weights=(1+em)*(1+v)/a*(weighted+2*(upperF(k,k)+106*eps*corr(k))/L**2)
    weights+=sum((r/l).ln()*sel(r) for l,r in nodes(cut,b))+2*sel(b)/L**2
    m1=(1+1/L+4/L**2 if short else 1+2/L)*weights/(2*(1-D('1e-15')))
    def switched(l,r):
        c=sum((y/x).ln()*((1-x-max(x,b))/max(x,b)).ln()/(1-x) for x,y in nodes(l,r))
        return (1+delta)*(1+4/L)*2*hi/(t3+2*g)*(c+2/L**2+((r/l).ln()+2/L**2)*(24*h/L+8/L**2))
    m2=switched(a,b)/2
    m3=switched(b,third)
    ap=D('.195')/D('.74')*(L**D('-.85')+(D('.041') if short else D('.082'))*D(64207011588780900912692)/(2*1500000)*L**3*((t2-D('.5'))*L).exp() + L**D('-.3')*((b/cut).ln()+2/L**2)/2)
    # Use the separately proved uniform 2000 endpoint rectangular error.
    rect=D('.001602')
    slacks=[]
    for t,beta,degree in zip((t1,t2,ts,t3),map(D,('3.85','1.9','3.3','8')),(94,72,0,0)):
        cost=D('.12').ln()+(D(degree)/16-1)*D(1500000).ln() if degree else 0
        slacks.append((D('.5')-t)*L-beta*L.ln()-cost)
    net=m0-m1-m2-m3-ap-rect-D('1e-6')
    print(L,'terms, AP, rect, net:',*(format(x,'.10f') for x in (m0,m1,m2,m3,ap,rect,net)))
    print('support',*(format(x,'.7f') for x in slacks))
    assert min(slacks)>0 and net>D('.009')
if __name__=='__main__':
    budget(2200,False)
    budget(2100,False)
    budget(2000,True)
