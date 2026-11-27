"""Independent upper budgets for middle-prime rectangles on two closed intervals."""
from decimal import Decimal as D, getcontext, ROUND_CEILING
from math import factorial, isqrt
getcontext().prec=48

def bound(L0,t0,L1,head=False):
    L,t,top=map(D,(L0,t0,L1))
    c=D(".205");a=D(".093"); b=D(".314"); h=t*L; u=D(".74")
    delta=D(".001"); log2=D(2).ln(); ell=(1+delta).ln(); gamma=D(4)/9
    normalization=(1+delta)*L**2/u
    tau=D(6)*delta.sqrt()/L
    outer=D("2.05")*(1+3*h/2+3*h*h/8+h**3/48)
    def p(k,B):
        return ((gamma*(2*B).ln()+k)**k/D(factorial(k))).sqrt()
    ranges=[((1-a)/2,D(".5")),((1-b)/2,D(1))]
    def sumw(k):
        k=D(k)
        if k==0:
            return sum(f*(1+(v-b)*L/ell) for v,f in ranges)
        if k<0:
            return sum(f*(k*b*L).exp() for v,f in ranges)/(1-(k*ell).exp())
        return sum(f*(k*v*L+k*ell).exp() for v,f in ranges)/(1-(-k*ell).exp())
    R=(c*L).exp(); H=h.exp()
    gain=D(1)
    if head:
        primes=[x for x in range(3,1001,2) if all(x%d for d in range(2,isqrt(x)+1))]
        C=D("9.354")*((1+t)*top/(998*D(1000).ln())).exp()
        gain=D(2)**-60
        for j in range(60):
            cap=1<<(j+1); lcap=D(cap).ln(); M=(5+lcap/2)**2
            product=1; factor=D(1)
            for p0 in primes:
                product*=p0
                if product>cap:break
                factor*=D(p0-1)/(p0-2)
                M=max(M,factor*(5+(lcap-D(product).ln())/2)**2)
            gain+=D(2)**(-j-1)*min(1,C*M/(t*L/2)**2)
    # Each ratio sum here has an endpoint-independent outward bound.
    first=tau*sumw(0)*D("2.05")*24*H*(-L/2).exp()*p(8,H)*gain
    second=tau*sumw("-.5")*6*outer*p(8,2*H)*(8+gamma*(4*H).ln())/(5*gamma*log2)
    third=tau*sumw(".5")*6*outer*(2*H)**gamma*p(7,H)*(-L/2).exp()/(1-2**(-gamma))
    ratio=2**(-D(5)/9)*p(7,2*R)/p(7,R)
    fourth=tau*sumw(0)*3*outer*(2*R)**gamma/R*p(7,R)/(1-ratio)
    fifth=sumw("-.25")*outer*(1+c*L)**2*L**2*((c-D(".25"))*L).exp()
    sixth=sumw(0)*outer*2*h/log2*(-a*L).exp()
    nums=[normalization*x for x in (first,second,third,fourth,fifth,sixth)]
    print('rectangle',L,top,'head',gain,'terms',*[format(n,'.9g') for n in nums],'sum',sum(nums))
    return sum(nums)

if __name__=='__main__':
    assert bound(1450,'.4688',1550)<D('.002732')
    assert bound(1000,'.462',1450,True)<D('.006')
