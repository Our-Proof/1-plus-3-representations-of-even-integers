"""Independent small-factor cancellation in the actual Selberg lcm on 425-450."""
from decimal import Decimal as D
from functools import lru_cache
from fractions import Fraction
from math import comb, factorial, prod
import r04_450_bands as base
from r04_endpoints import p1000, ln2
@lru_cache(None)
def sperner_lines():
    # Binomial midpoint mass is nonincreasing in n, with equal successive odd/even levels.
    mass=[Fraction(comb(n,n//2),2**n) for n in range(65)]
    lines=[]
    for slope in (*mass[1:30:2],Fraction(1,4),Fraction(1)):
        assert mass[-1]<slope
        intercept=max(Fraction(0),*(2**n*(w-slope) for n,w in enumerate(mass)))
        lines.append((D(slope.numerator)/D(slope.denominator),D(intercept.numerator)/D(intercept.denominator)))
    return lines
def ceiling_weight(u,j,B,merged=False):
    m,x,y=base.gcd_moments(merged)[min(j,14)]
    centre=B+u/2
    w=centre**2*m-centre*x+y/4
    if j>=15:
        K=D(32768); shift=centre-K.ln()/2
        primitive=lambda x:x**2+x+D('.5')
        integral=2**(j+1)*primitive(B)-K*primitive(shift)
        w+=D(2)/3*(shift**2+integral/2)
    return w*(1+D('1e-33'))+D('1e-30')

@lru_cache(None)
def colour_moment_factors():
    """Wheel-harmonic moment ratios, valid at convolution logs >= .185*220*8/9 or *3/4."""
    wheel=(2,3,5,7,11,13);rho=D(prod(p-1 for p in wheel))/prod(wheel)
    delay=D('2.06')
    output=[]
    for lam,m,frac,upper in ((8,8,D(8)/9,D('.19041')),(8,7,D(8)/9,D('.2912')),(3,3,D(3)/4,D('.64562'))):
        h=frac*D('.185')*220
        ds=[(D(0),D(1))]
        for p in wheel[1:]:
            ds += [(l+D(p).ln()-D('1e-30'),w*lam/p+D('1e-30')) for l,w in ds]
        assert all(l+m*delay<h for l,w in ds)
        for k in range(m+1):
            n=sum(w*sum(D(comb(m,j))*rho**j/D(factorial(j))*comb(j,k)*(h-l-j*delay)**(j-k) for j in range(k,m+1)) for l,w in ds)
            d=D(comb(m,k))*(h/2+m)**(m-k)*D('.5')**k/D(factorial(m))
            assert n/d+D('1e-25')<upper**2
        output.append(upper)
    return (*output,D(1))

@lru_cache(None)
def coefficient_pair(L,R,t,sperner=False,mask_shell=False,outer_colour=False,cross_cap=False,wheel_moments=False,risk_floor=None):
    merged=L<425
    log_size=(1+t)*R
    C=D('9.354')*(log_size/(998*D(1000).ln())).exp()
    den=(t*L/2)**2
    cutoffs=(1,3,5,7,11,13);Cp={};sh={}
    for cutoff in cutoffs:
        small=D(1);shift=D(0)
        for p in p1000:
            if p>cutoff:break
            small*=D(p-1)/(p-2);shift+=D(p).ln()/2
        consumed=D(0);res=D(1)
        for p in p1000:
            if p<=cutoff:continue
            consumed+=D(p).ln()
            if consumed>log_size+D('1e-30'):break
            res*=D(p-1)/(p-2)
        else:raise ArithmeticError('finite list too short')
        Cp[cutoff]=min(C/small,res)*(1+D('1e-33'))
        sh[cutoff]=shift
    def ratio(lo,hi):
        return (D(2)/3)*(D(3)/8*hi+3)**D('1.5')/D(6).sqrt()*D(40320).sqrt()/(D(4)/9*lo+8)**4
    floor=D('.185' if L<370 else '.205')
    if risk_floor is not None:
        floor=D(risk_floor);assert D('.185')<=floor<t
    lo=floor*L
    risk=max(ratio(lo,lo),D(2)/3*(-5*lo/72).exp()*(D(3)/8*lo+2)/D(2).sqrt()*D(5040).sqrt()/(D(4)/9*lo+7)**D('3.5'))
    headratio=ratio(ln2+t*L,ln2+t*R)
    xi=(-D(4)/9*ln2).exp()
    third=xi**61
    thresholds={}
    if L<400:
        for k in range(1,14):
            direct=sum(D(p).ln() for p in p1000 if p<=2**k) if 2**k<=1000 else D('Infinity')
            nine=sum(D(p).ln() for p in p1000 if p*p<=2**k)+8*k*ln2
            thresholds[k]=min(direct,nine)+D('1e-31')
    mask_profiles=[]
    if mask_shell:
        assert merged
        seeds=(3,5,7,11,13)
        for mask in range(32):
            ds=[(D(0),D(1))]
            for j,p in enumerate(seeds):
                if mask>>j&1: ds += [(x+D(p).ln(),w*D(p-1)/(p-2)) for x,w in ds]
            log_known,P=ds[-1]
            cap=log_size-log_known+D('1e-25'); outside=D(1)
            for p in p1000:
                if p<=13: continue
                cap-=D(p).ln()
                if cap<0:break
                outside*=D(p-1)/(p-2)
            else: raise ValueError('not enough small primes')
            mask_profiles.append((outside*P/den+D('1e-34'),tuple((x,w*w) for x,w in ds)))
        def mask_effective(fn):
            cache={}
            def f(z):
                if z not in cache:cache[z]=fn(guard+z)
                return cache[z]
            return max(c*min(f(z)/p for z,p in ds) for c,ds in mask_profiles)+D('1e-29')
    two_outer=unit_outer=D(1)
    if outer_colour:
        # Squarefree q=rs retains its colours on s in the linear head.
        from math import prod
        twop=prod((1+D(2)/(p*(p-1)) for p in p1000),start=D(1))*D('.002').exp()
        unitp=prod((1+D(1)/(p*(p-1)) for p in p1000),start=D(1))*D('.001').exp()
        assert twop+D('1e-32')<D('1.643') and unitp+D('1e-32')<D('1.297')
        two_outer=D('1.643')/D('2.05');unit_outer=D('1.297')/D('2.05')
    f8=f7=f3=f2=D(1)
    if wheel_moments:
        assert L>=220
        f8,f7,f3,f2=colour_moment_factors()
    total=D(2)**-60
    guard=D('1.60'); cap3=max(Cp[3],D('.844')**(2 if merged else 1)*Cp[1])
    for j in range(60):
        X=2**(j+1);u=(j+1)*ln2;g=1;prod=D(1)
        mx=(guard+u/2)**2
        for p in p1000:
            g*=p
            if g>X: break
            prod*=D(p-1)/(p-2)
            mx=max(mx,prod*(guard+(u-D(g).ln())/2)**2)
        old=min(1,cap3*((guard+u/2)**2 if merged else mx)/den)
        if mask_shell:old=min(old,mask_effective(lambda B:(B+u/2)**2))
        if cross_cap: assert mask_shell and merged
        risk_limit=old if cross_cap else D(1)
        raw_cap=old
        old*=f8
        k=max((i for i,bound in thresholds.items() if t*L-2*u>bound),default=0)
        def mass(B):
            full=ceiling_weight(u,j,B,merged)
            if not k:return full
            small=ceiling_weight(u-k*ln2,j-k,B+k*ln2/2,merged) if j+1>k else D(0)
            return (full+small)/2
        colour=min(cap3*mass(guard),*(Cp[p]*mass(guard+sh[p]) for p in cutoffs))/den
        if mask_shell:colour=min(colour,mask_effective(mass))
        r34=D(2)/3*(-5*lo/72).exp()*(D(3)/8*lo+2)/D(2).sqrt()*D(5040).sqrt()/(D(4)/9*lo+7)**D('3.5')
        third_here=raw_cap*f7
        if colour*risk<=risk_limit and colour*headratio*two_outer*f3<old:
            third_here=min(1,colour*r34*f2)
            old=colour*headratio*two_outer*f3
        if sperner and j<=7:
            assert merged
            rawhead=D(40320).sqrt()/(3*(8+D(4)/9*(ln2+t*L))**4)
            supports=[]
            for n in range(1,X+1,2):
                if any(n%(p*p)==0 for p in p1000 if p*p<=n):continue
                gamma=D(1)
                omega=0
                for p in p1000:
                    if p>n:break
                    if n%p==0:
                        gamma*=D(p-3)/(p-2)
                        omega+=1
                count=sum(1 for p in p1000 if p<=X//n and n%p)
                slope,bump=min(sperner_lines(),key=lambda line:line[0]*headratio*two_outer*f3/2**omega+line[1]*2**count*rawhead*unit_outer)
                supports.append((D(n).ln(),slope*gamma/2**omega,bump*2**count*gamma))
            # All remaining local divisors have g<=X; their Selberg tails are positive.
            tail=lambda B:sum(bump*(B+(u-ln)/2)**2 for ln,weight,bump in supports)
            allcol=lambda B:sum(weight*(B+(u-ln)/2)**2 for ln,weight,bump in supports)
            def effective(fn):
                x=min(cap3*fn(guard),*(Cp[p]*fn(guard+sh[p]) for p in cutoffs))/den
                return min(x,mask_effective(fn)) if mask_shell else x
            linear,unit=effective(allcol),effective(tail)
            raw12=D(40320).sqrt()/(3*(8+D(4)/9*lo)**4)
            raw34=D(5040).sqrt()*(-D(4)/9*lo).exp()/(3*(7+D(4)/9*lo)**D('3.5'))
            candidate=linear*headratio*two_outer*f3+unit*rawhead*unit_outer
            guard12=linear*ratio(lo,lo)+unit*raw12
            guard34=linear*r34+unit*raw34
            if max(guard12,guard34)<=risk_limit and candidate<old:
                old=candidate
                third_here=linear*r34*f2+unit*raw34
        third+=(1-xi)*xi**(j+1)*third_here
        total+=D(2)**(-j-1)*old
    return total+D('1e-33'),third+D('1e-33')
def cancelled_head(L,R,t):return coefficient_pair(L,R,t)[0]
def third_ratio(L,R,t):return coefficient_pair(L,R,t)[1]
def run(l,r,ts,t,small,net,b='.326',c='.21',third=True):
    return base.budget(l,r,ts,t,'0',small,bst=b,cut=c,net0=net,gcd=cancelled_head,
                       stratified=True,top_abel=third_ratio if third else True,cancel_ap=True)
if __name__=='__main__':
    assert run(425,430,'.4865','.445','2.371293438','5.367397770')>D('.00372686')
    assert run(440,445,'.4865','.446','2.367085573','5.367477514')>D('.01462290')
    assert run(430,435,'.4865','.445','2.369594632','5.367446037')>D('.00770737')
    assert run(435,440,'.4865','.4455','2.368532636','5.367463714')>D('.01109623')
    assert run(445,450,'.4865','.4465','2.366042942','5.367505558')>D('.01758199')
