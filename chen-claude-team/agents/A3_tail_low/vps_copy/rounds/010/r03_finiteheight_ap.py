"""Finite-height unconditional AP error at x<=4.01e18 using BMOR Prop2.1.

Parameter proposals use floats only; every accepted bound is evaluated with
rational arithmetic and adverse log/constant rounding.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import log, prod, isqrt
from r03_directional import H,U,HM,P,logb,ceilq,floorq,sqrt_hi,error_top,square_upper,GROUPS,group_coef

PI=F('3.14159'); C1=F('.399'); C2=F('5.338'); UROOT=sqrt_hi(U)
PP=2123000000 # global non-first-prime-power log mass above bound from Büthe

@lru_cache(None)
def factors(q):
    qs=[];n=q
    for p in range(2,isqrt(q)+2):
        if n%p==0:
            qs.append(p)
            while n%p==0:n//=p
        if p*p>n:break
    if n>1:qs.append(n)
    assert prod(qs)>1 and q%prod(qs)==0
    return tuple(qs)

@lru_cache(None)
def phi(q):
    v=q
    for p in factors(q):v=v//p*(p-1)
    return v

@lru_cache(None)
def constants(q):
    assert 3<=q<=10**5
    v=phi(q); T=F(10**8,q)
    lq=logb(q)[1]; lT=logb(T)[1]; lqT=logb(10**8)[1]; lU=logb(U)[1]
    # Proposition 2.5 gives N(t,chi) <= B(t), conductor <=q.
    # B(t) = t/pi log(qt) + C1 log(qt)+C2.
    B1=lq/PI+C1*lq+C2
    BT_over_T=lqT/PI+(C1*lqT+C2)/T
    low=2*B1+BT_over_T +(lq*lT+lT*lT/2)/PI+C1*(lq+1)+C2
    w=(F(1,2)+sum(F(1,p-1) for p in factors(q)))*lU+4*lq+F('13.4')
    return v,T,lqT,low,w


def cost(q,m,c,approx=False):
    v,T,lqT,low,w=constants(q)
    if approx:T,lqT,low,w=map(float,(T,lqT,low,w));c=float(c)
    delta=c/T
    # U contributions dominate above T by beta<1.  Integrating N(t)/t^{m+2}
    # and using A_m(delta)<=2^m delta^-m(1+m delta)^(m+1), simplify T powers.
    high=((m+1)/(float(PI) if approx else PI)*(lqT/m+F(1,m*m))
          +((float(C1) if approx else C1)*(lqT+F(1,m+1))+(float(C2) if approx else C2))/T)
    high*=U*(2/c)**m*(1+m*delta)**(m+1)
    low_term=UROOT*(1+m*delta/2)*low
    smooth=U*m*delta/(2*v)
    return high+low_term+smooth+w

@lru_cache(None)
def finite_error(q):
    # A finite heuristic grid; no optimality assumption is used.
    v,T,lqT,low,w=constants(q);tf=float(T); lf=float(lqT); lowf=float(low);wf=float(w)
    def proposal(m,k):
        cc=k/2;dd=cc/tf
        high=((m+1)/float(PI)*(lf/m+1/(m*m))+(float(C1)*(lf+1/(m+1))+float(C2))/tf)
        return U*high*(2/cc)**m*(1+m*dd)**(m+1)+UROOT*(1+m*dd/2)*lowf+U*m*dd/(2*v)+wf
    _,m,k=min((proposal(m,k),m,k) for m in range(3,31) for k in range(5,49))
    c=F(k,2)
    assert 0<c/constants(q)[1] < F(H-10**14-4,m*(H-10**14-2))
    e=cost(q,m,c)
    assert isinstance(e,F)
    return e,m,c


def bt(h,q):
    return 2*h*logb(U)[1]/(phi(q)*logb(F(h,q))[0]) if q<h else logb(U)[1]*(h//q+1)

@lru_cache(None)
def class_bounds(h,q,mode="finite"):
    # Directed theta interval bounds; psi lower loses non-first powers once.
    upper=bt(h,q);lower=F(0)
    if q<=10**5 or mode=="GRH":
        if mode=="GRH":
            # This use is only for squarefree q in the rough sieve.
            l=logb(U)[1]; d=sum(F(p-2,p-1)*logb(p)[1] for p in factors(q))
            e=2*UROOT*((l/(2*PI)+2)*d+l*l/(8*PI)+2)
        else:e=2*finite_error(q)[0]
        a=F(h,phi(q))
        upper=min(upper,a+e)
        lower=max(lower,a-e-PP)
    return lower,upper


def masks(mask):
    s=mask
    while True:
        yield s
        if not s:return
        s=(s-1)&mask


def rough_tables(h,k,mode):
    ps=P[:k]; size=1<<k
    qs=[prod(ps[i] for i in range(k) if mask>>i&1) for mask in range(size)]
    cols=[prod(ps[i]-2 for i in range(k) if mask>>i&1) for mask in range(size)]
    b=[None]+[class_bounds(h,q,mode) for q in qs[1:]]
    base=h-error_top(U); lower=[base]*size; ies=[base]*size; paths=[None]*size
    for mask in range(1,size):
        ie=base
        for s in masks(mask):
            if s:ie+=b[s][0] if s.bit_count()%2==0 else -b[s][1]
        ies[mask]=ie;best=ie;path=('IE',mask)
        for i,p in enumerate(ps):
            if not mask>>i&1:continue
            prior=mask^(1<<i)
            cost,t=min((cols[t]*b[t|(1<<i)][1],t) for t in masks(prior))
            if lower[prior]-cost>best:best=lower[prior]-cost;path=('CRT',prior,i,t,cost)
        lower[mask]=best;paths[mask]=path
    return lower,ies,paths


def square_conditioned(h,k):
    # All candidate points obey the small-prime exclusions imposed in the
    # rough sieve. Extra bad square classes can be charged using ANY subset
    # of those exclusions, and if possible disjoint from the first square.
    ps=P[:k]; first=P[k]; lg=logb(U)[1]
    choices=[(prod(ps[i] for i in range(k) if mask>>i&1),prod(F(ps[i]-2,ps[i]-1) for i in range(k) if mask>>i&1)) for mask in range(1<<k)]
    def fac(b):
        proposals=[]
        for d,c in choices:
            q=b*b*d
            if q<h:proposals.append((float(c)/log(h/q),q,c,False))
            if b>first and q*first**2<h:
                score=float(c)*((first-2)/(first-1)/log(h/(q*first))+1/first/log(h/(q*first**2)))
                proposals.append((score,q,c,True))
        _,q,c,split=min(proposals)
        if split:return c*(F(first-2,first-1)/logb(F(h,q*first))[0]+F(1,first)/logb(F(h,q*first**2))[0])
        return c/logb(F(h,q))[0]

    bad=sum(2*lg*fac(p)/(p*(p-1)) for p in P if first<=p<=100)
    for a,b in zip(GROUPS,GROUPS[1:]):
        bad+=2*lg*group_coef(a,b,tuple(ps))*fac(b)
    bad+=lg*F(h+1,h)/GROUPS[-1]
    return h*bad


def square_finite_union(h):
    # Fictitious unit targets may enlarge empty bad classes, as in directional.
    lg=logb(U)[1]
    def upper(q):return class_bounds(h,q)[1] if q<=1000 else bt(h,q)
    bad=F(0)
    for p in P:
        if p>100:break
        fee=upper(p*p)
        if p>3:fee=min(fee,upper(3*p*p)+2*upper(9*p*p))
        bad+=fee
    for a,b in zip(GROUPS,GROUPS[1:]):
        x=b*b
        c=1/logb(F(h,x))[0]
        if 9*x<h:c=min(c,F(1,2)/logb(F(h,3*x))[0]+F(1,3)/logb(F(h,9*x))[0])
        bad+=2*h*lg*group_coef(a,b,())*c
    bad+=(h+1)*lg/GROUPS[-1]
    return h-error_top(U)-bad


def main():
    h=HM-1
    for q in [3,5,7,9,15,21,25,35,45,75,105,225,1155]:
        e,m,c=finite_error(q)
        a,b=class_bounds(h,q)
        print('q',q,'m',m,'delta*T',c,'endpoint error ceil',ceilq(e),'interval lower/upper',floorq(a),ceilq(b))
    print('finiteheight two-class outside mass floor',floorq(h-error_top(U)-class_bounds(h,9)[1]-class_bounds(h,25)[1]))
    sf=square_finite_union(h)
    print('finiteheight all-square-free mass lower',floorq(sf))
    # Even an idealized exact-three-only debit is still too large when all
    # upper fees in this uniform ordinary branch are charged separately.
    from r03_p2_interface import singular_cap,rv_pair
    sn=singular_cap((3,5,7))[0];pairs=[(3,5),(3,7),(3,11),(3,13),(5,7),(3,17),(3,19),(3,23),(5,11),(3,29),(3,31),(5,13)]
    fees=sum(rv_pair(h+1,r,s,sn)[0] for r,s in pairs)
    print('finiteheight squarefree minus these twelve RV exact-three caps',floorq(sf-fees),'caps',ceilq(fees))
    for mode in ['finite','GRH']:
        n=7
        lowers,ies,paths=rough_tables(h,n,mode)
        for k in range(1,n+1):
            mask=(1<<k)-1;r=lowers[mask]
            s=r-square_conditioned(h,k) if r>0 else r
            path=paths[mask]
            print(mode,'rough cutoff',P[k-1],'IE',floorq(ies[mask]),'best',floorq(r),'plus conditioned squarefree',floorq(s),'path',path if path[0]=='IE' else path[:4]+(ceilq(path[4]),),flush=True)
            if s>0:
                m=1;j=0
                while m*P[k+j]<=h+1:m*=P[k+j];j+=1
                print('  squarefree Omega<=',j,'maximal smallest product',m,'next product',m*P[k+j],flush=True)


if __name__=='__main__':main()
