"""Two-colour Selberg shell estimates retaining three-colour cross-term caps."""
from decimal import Decimal as D, getcontext
from functools import lru_cache
from math import factorial, isqrt

getcontext().prec=46
ps=[p for p in range(3,1001,2) if all(p%i for i in range(3,isqrt(p)+1,2))]


def ratios(t):
    # t=log(2B). Compare the bounds actually used for the two moment sums.
    d,g=D(4)/9,D(3)/8
    two3=(g*t+3)**D('1.5')/D(factorial(3)).sqrt()
    two2=(g*t+2)/D(2).sqrt()
    three8=(d*t+8)**4/D(factorial(8)).sqrt()
    three7=(d*t+7)**D('3.5')/D(factorial(7)).sqrt()
    return (D(2)/3)*two3/three8,(D(2)/3)*(-D(5)*t/72).exp()*two2/three7


@lru_cache(maxsize=2)
def gcd_table(merged=False):
    """Rounded masses for squarefree odd gcds in 32 bins per doubling."""
    cutoff=32768
    scale=1<<48
    low=[0]*cutoff
    high=[0]*cutoff
    low[1]=high[1]=scale
    least=list(range(cutoff))
    for p in range(3,isqrt(cutoff)+1,2):
        if least[p]==p:
            for n in range(p*p,cutoff,2*p):
                if least[n]==n: least[n]=p
    bins={}
    for n in range(1,cutoff,2):
        if n>1:
            p=least[n]; m=n//p
            if m%p==0: continue
            den=2*(p-2); num=p-(3 if merged else 1)
            low[n]=low[m]*num//den
            high[n]=(high[m]*num+den-1)//den
        base=1<<(n.bit_length()-1)
        cell=(n-base)*32//base
        left=base+base*cell//32
        bins[left]=bins.get(left,0)+high[n]
    moments=[]
    mass=first=second=D(0)
    for k in range(1,16):
        for left in range(1<<(k-1),1<<k):
            if left in bins:
                w=D(bins[left])/scale; v=D(left).ln()
                mass+=w; first+=w*v; second+=w*v*v/4
        moments.append((mass,first,second))
    return moments,D(sum(low))/scale


def weighted_gcd(u,j,guard,merged=False):
    moments,mass_lower=gcd_table(merged)
    precision=14
    cutoff=D(1<<(precision+1))
    mass,first,second=moments[min(precision,j)]
    centre=guard+u/2
    total=mass*centre**2-first*centre+second
    if j>precision:
        density=D('.2')+D(4)/15*D('1.256')*(1/cutoff.ln()+1/(3*(cutoff/3).ln()))
        intercept=D('1.4')
        if merged:
            density=1/D(12)+D('.314')/cutoff.ln()
            intercept=D('1.25')
        cap=D(1<<(j+1))
        val=guard+(u-cutoff.ln())/2
        area=cap*(guard**2+guard+D('.5'))-cutoff*(val**2+val+D('.5'))
        total+=density*area+(density*cutoff+intercept-mass_lower)*val**2
    return total*(1+D('1e-35'))+D('1e-28')


def head(L,t,L_end=None,tally_gcd=False,cancel_small=False,top_anchored=False,merged=False,balance=False):
    L,t=map(D,(L,t));top=D(L_end) if L_end is not None else L
    ln2=D(2).ln(); guard=D('1.60')
    C=D('9.354')*((1+t)*top/(998*D(1000).ln())).exp()
    caps={}
    if cancel_small:
        full=D(1)
        for skip in (1,3,5,7,11,13):
            if skip>1: full*=D(skip-1)/(skip-2)
            upper=C/full
            running=0; mass=D(1)
            for p in ps:
                if p<=skip: continue
                running+=D(p).ln()
                if running>(1+t)*top+D('1e-32'):
                    upper=min(upper,mass*(1+D('1e-36')))
                    break
                mass*=D(p-1)/(p-2)
            caps[skip]=upper
    Rlog=t*L/2; risk=max(ratios(D('.205')*L+(0 if top_anchored else ln2)))
    hr=ratios(t*L+ln2)[0]
    total=D(0)
    thresholds={}
    if balance:
        assert merged
        for k in range(1,14):
            # Either one factor exceeds 2^k or nine factors exceed sqrt(2^k).
            direct=sum(D(p).ln() for p in ps if p<=2**k) if 2**k<=1000 else D('Infinity')
            two=sum(D(p).ln() for p in ps if p*p<=2**k)+8*k*ln2
            thresholds[k]=min(direct,two)+D('1e-32')
    for j in range(60):
        cap=1<<(j+1); u=(j+1)*ln2; g=1; ratio=D(1); first=(guard+u/2)**2
        width=max((k for k,bound in thresholds.items() if t*L-2*u>bound),default=0)
        def mass(c):
            full=weighted_gcd(u,j,c,merged)
            if not width: return full
            extra=weighted_gcd(u-width*ln2,j-width,c+width*ln2/2,merged) if j+1>width else D(0)
            return (full+extra)/2
        mx=first
        for p in ps:
            g*=p
            if g>cap:break
            ratio*=D(p-1)/(p-2)
            mx=max(mx,ratio*(guard+(u-D(g).ln())/2)**2)
        if merged:
            assert cancel_small
            mx=first
        old=min(1,C*mx/Rlog**2)
        integral=cap*(guard**2+guard+D('.5'))-first-guard-u/2-D('.5')
        colour=C*(first+integral/2)/Rlog**2
        if tally_gcd:
            colour=min(colour,C*mass(guard)/Rlog**2)
        if cancel_small:
            assert tally_gcd
            cap3=max(caps[3],D('.844')**(2 if merged else 1)*caps[1])
            old=min(old,cap3*mx/Rlog**2)
            colour=min(colour,cap3*mass(guard)/Rlog**2)
            shift=D(0)
            for p in (3,5,7,11,13):
                shift+=D(p).ln()/2
                val=mass(guard+shift)
                colour=min(colour,caps[p]*val/Rlog**2)
        if colour*risk<=1:
            old=min(old,colour*hr)
        total+=old*D(2)**(-j-1)
    return total+D(2)**-60+D('1e-36')


if __name__=="__main__":
    from r06_middle import costs
    for n,t,high in ((500,'.444',550),(550,'.449',600),(600,'.452',650),(650,'.454',700),(700,'.458',750)):
        v=costs(n,t,retain_complement=True)
        r=head(n,t,high)
        print(n,t,'cross',max(ratios(D('.205')*n+D(2).ln())),'head',r,'total',v[0]*r+sum(v[1:]))
