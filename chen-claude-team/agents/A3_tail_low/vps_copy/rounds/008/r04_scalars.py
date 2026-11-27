"""Independent upper/lower Riemann sums for the two median-prime budgets."""
from math import ceil
from decimal import Decimal as D, getcontext
getcontext().prec=48
log=lambda x:D(x).ln()
exp=lambda x:D(x).exp()
from r04_middle import bound

def run(L, ceiling, direct_depth=None, rectangle_left=None, adaptive_guard=5):
    adaptive=L==1000
    a=D(".093");b=D(".314");c=D(".22") if adaptive else D(".212")
    delta=D(".001"); U=D(".74"); eps=D(".000047127"); v=D("1e-10")
    T=1000 if adaptive else 100
    rho=D(T+1)/(T+2); gain=D("1.26")/ceiling
    if adaptive:
        t1=t2=D(".474");ts=D(".489");t3=D(direct_depth or ".462")
        tail=adaptive_guard;point=D("1.675")
    else:
        def depth(k,beta):return D(".5")-((log(D(".12"))+(D(k)/16-1)*log(1500000) if k else 0)+beta*log(L)+D(".04"))/L
        t1,t2,ts=depth(94,D("3.10")),depth(72,D("1.14")),depth(0,D("1.38"))
        t3=D(".4688");tail=2;point=D("1.313")
    gmin=D("1.781072");gmax=D("1.781073")
    # J(x) is increasing for x from 3 through the required largest argument < 5.
    n=8192
    J=lambda s:log(s-2)/(s-1)
    ilo=[0];ihi=[0]
    for j in range(2*n):
        ilo.append(ilo[-1]+J(3+D(j)/n)/n)
        ihi.append(ihi[-1]+J(3+D(j+1)/n)/n)
    def F(s):
        m=max(0,ceil((s-3)*n+D("1e-8")))
        return 2*gmax*(1+ihi[m])/s
    def f(s):
        dx=(s-4)/n
        return 2*gmin/s*(log(s-1)+sum(dx*ilo[max(0,int(j*dx*n-D("1e-8")))]/(3+(j+1)*dx) for j in range(n)))
    def h(s):return min(1,exp(2-s),3/s*exp(2-s)) if s>=3 else min(1,exp(2-s))
    s=t1/a
    if adaptive:
        zero=(rho-D("1e-12"))*(1-v)/a*(f(s)-108*eps*h(s)-D(".000870182"))
        med=0
    else:
        up=D(33467983575835)/(1<<58);dn=D(33133577174148)/(1<<58);med=D(1451170582902130)/(1<<58)
        zero=(rho-D("1e-12"))*(1-v)/a*((1+up)*(f(s)-108*eps*h(s))-(dn+up)*(F(s)+106*eps*h(s)))
    def den(x):
        w=(ts-x)/2; lim=(ts-c)/2
        loss=(w+D(tail)/L)*log(w/a)-(w-a) if w>a else 0
        return w+gain-(1+D("1e-12"))*(loss+(max(0,lim-a)+D(tail)/L)/(a*L)**2)
    def ros(x):return F((t2-x)/a)+106*eps*h((t2-x)/a)
    def integrate(ll,rr,fun):
        d=(rr-ll)/n
        return sum(d*fun(ll+j*d,ll+(j+1)*d) for j in range(n))
    one=rho/(2*(1-D("1e-15")))*((1+med)*(1+v)/a*(integrate(a,c,lambda l,r:ros(r)/l)+2*ros(c)/L**2)+integrate(c,b,lambda l,r:gmax/den(r)/l)+2*gmax/den(b)/L**2)
    triple=[]
    for l,r in ((a,b),(b,D(1)/3)):
        C=integrate(l,r,lambda x,y:log((1-x-max(b,x))/max(b,x))/(x*(1-x)))
        triple.append((1+delta)*(rho+D(4)/L+delta/((1+delta)*(T+2))+D("1e-12"))*2*gmax/(t3+2*gain)*(C+D(2)/L**2+(log(r/l)+D(2)/L**2)*(24*log(1+delta)/L+D(8)/L**2)))
    if adaptive:
        # These two R01 taxes are initially charged separately for the isolated endpoint.
        ordinary=D(".037553")+D(".00011541")*point/(D(".213")*L)
        aqap=point*D("2.17")**2*D(".47")*gmax**2/(2*U*den(b)**2)*exp((ts-D(".5"))*L)*(log(b/c)+D(2)/L**2)
    else:
        ordinary=point/(U*L)*(L**(-D(".1"))+D(".041")*42903300784599412480693/(2*1500000)*L**3*exp((t2-D(".5"))*L))
        aqap=point*D("2.17")**2*D(".47")/(2*U**3*D(".087")**2)*exp((ts-D(".5"))*L)*(log(b/c)+D(2)/L**2)
    rectangle=bound(rectangle_left or L,str(t3),ceiling,adaptive and direct_depth is None)
    net=zero-one-triple[0]/2-triple[1]-ordinary-aqap-rectangle-D("1.1e-6")
    print(L,ceiling,'m0',zero,'m1',one,'m2,m3',triple[0]/2,triple[1],'AP',ordinary,aqap,'net',net)
    if adaptive:
        # Budget for all four ordinary adaptive taxes (restore the first main-term loss as well).
        print('four-tax cap',net+ordinary+(rho-D("1e-12"))*(1-v)/a*D(".000870182"))
    if direct_depth is not None:
        return net+ordinary+(rho-D("1e-12"))*(1-v)/a*D(".000870182")
    return net

if __name__=='__main__':
    assert run(1450,1550)>D(".006")
    assert run(1000,1000)>D(".039")
    assert run(1000,1450)>D(".024")
    assert run(1000,1450,".458",1000,2)>D(".06100")
