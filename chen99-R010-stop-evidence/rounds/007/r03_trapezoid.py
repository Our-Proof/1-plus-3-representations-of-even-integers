"""Trapezoid-weighted ordinary and switched sieves under the large-scale AP lemma."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'005'))
from r03_higher import D,Q,d,low,high,upper_eg
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'006'))
from r06_selberg import costs
from r10_selberg_cost import factorial_costs


def budget(L0=1750, short=False, variant='standard', middle_t=None):
    L=D(L0); ceiling=D(1900); a,b,cut=map(Q,('.093','.314','.212'))
    betas=[D(x) for x in ('3.10','1.14','1.38','8')]
    if variant=='cross':betas[-1]=D('6.3')
    if variant in ('tuned','mean'):
        b,cut=Q('.322'),Q('.190')
        betas[:3]=[D('3.10'),D('.90'),D('1.40')]
    refined=variant in ('tuned','mean') and L0<1375
    both=variant=='mean' and L0<1300
    if variant=='mean':betas[2]=D('1.15')
    if both:betas[0]=D('1.05')
    if refined:cut=Q('.183')
    T=D(1500000)
    depths=[D('.5')-((D('.12').ln()+(D(k)/16-1)*T.ln() if k else D(0))+be*L.ln()+D('.04'))/L
            for k,be in zip((94,72,0,0),betas)]
    if middle_t is not None:depths[-1]=D(middle_t)
    t1,t2,ts,t3=map(Q,depths)
    eps,v,U=D('.000047127'),D('1e-10'),D('.74')
    eta,neg,medium=[D(n)/(1<<58) for n in (33467983575835,33133577174148,1451170582902130)]
    delta=D('.001'); ell=(1+delta).ln(); n=4096
    def correction(s):
        return D(1) if s<=2 else ((2-d(s)).exp() if s<=3 else 3*(2-d(s)).exp()/d(s))
    shapeT=100 if L0<=1550 and variant!='cross' else 1000
    Tden=shapeT+2
    shape=D(shapeT+1)/Tden
    pointwise=D('1.313') if L0<=1550 and variant!='cross' else D('1.675')
    tailguard=D(2 if L0<=1550 and variant!='cross' else 5)
    if L0<=1550 and variant!='cross':ceiling=D(1450 if variant=='tuned' else (1550 if middle_t else 1600))
    lower_count=shape-D('1e-12')
    upper_count=shape
    gain=D('1.26')/ceiling if short else D(0)
    density=D('.041')
    if refined:tailguard=D('1.60');ceiling=D(1350 if variant=='mean' else 1375)
    if both:ceiling=D(1300)
    if refined:gain=D('1.26')/ceiling
    s=t1/a
    m0=lower_count*(1-v)/d(a)*((1+eta)*(low(s)-108*eps*correction(s))-(eta+neg)*(high(s,s)+106*eps*correction(s)))
    wmax=d((ts-cut)/2); ax=d(a)
    finite=(max(D(0),wmax-ax)+tailguard/L)/(ax*L)**2
    def sel(x):
        w=d((ts-x)/2)
        excess=(w+tailguard/L)*(w/ax).ln()-(w-ax) if w>ax else D(0)
        return upper_eg/(w+gain-(1+D('1e-12'))*(excess+finite))
    sums=[D(0)]*4
    mean_square=D(0)
    for j in range(n):
        p=a+(cut-a)*j/n; q0=a+(cut-a)*(j+1)/n
        slo,shi=(t2-q0)/a,(t2-p)/a
        sums[0]+=d((q0-p)/p)*(high(slo,shi)+106*eps*correction(slo))
        p=cut+(b-cut)*j/n; q0=cut+(b-cut)*(j+1)/n
        sums[1]+=d((q0-p)/p)*sel(q0)
        if variant=='mean':mean_square+=d((q0-p)/p)*(sel(q0)/upper_eg)**2
        for i,(lo,hi) in enumerate(((a,b),(b,Q(1,3)))):
            p=lo+(hi-lo)*j/n; w=max(b,p)
            sums[2+i]+=d((hi-lo)/n/(p*(1-p)))*d((1-p-w)/w).ln()
    k=(t2-cut)/a
    m1=upper_count/(2*(1-D('1e-15')))*((1+medium)*(1+v)/ax*(sums[0]+2*(high(k,k)+106*eps*correction(k))/L**2)+sums[1]+2*sel(b)/L**2)
    def triple(C,x,y):
        factor=1+4/L if variant=='cross' else shape+4/L+delta/((1+delta)*Tden)+D('1e-12')
        return (1+delta)*factor*2*upper_eg/(d(t3)+2*gain)*(C+2/L**2+(d(y/x).ln()+2/L**2)*(24*ell/L+8/L**2))
    m2=triple(sums[2],a,b)/2; m3=triple(sums[3],b,Q(1,3))
    T=D(1500000); A=D(42903300784599412480693)
    cap=[(D('.5')-d(t))*L-be*L.ln()-(D('.12').ln()+(D(k0)/16-1)*T.ln() if k0 else D(0)) for t,be,k0 in zip((t1,t2,ts,t3),betas,(94,72,0,0))]
    if middle_t:cap[-1]=D(0) # The direct Selberg support has H3 equal to D3.
    from math import isqrt,prod
    ps=[p for p in range(3,2001,2) if all(p % i for i in range(3,isqrt(p)+1,2))]
    assert 1000*prod(p-1 for p in ps if p>100)<1637*prod(p-2 for p in ps if p>100)
    assert 1000*prod(p*(p-2)+2 for p in ps if p<=100)<2133*prod(p*(p-2) for p in ps if p<=100)
    assert D('2.133')*(1/D(99)).exp()<D('2.16')
    loc=D('.45') if refined else D('.47')
    assert D('1.637')*(L/(1998*D(2000).ln())).exp()/4<loc
    assert d((ts-b)/2)*L>100
    min_den=D('.085') if variant in ('tuned','mean') else D('.087')
    assert min_den < upper_eg/sel(b)
    base=pointwise/(U*L)*(L**(3-betas[0])+density*A/(2*T)*L**3*((d(t2)-D('.5'))*L).exp())
    Aconst=D('.757') if refined else D('.74')
    near=pointwise/L*D('2.17')**2*loc/(2*U*Aconst**2*min_den**2)*L*((d(ts)-D('.5'))*L).exp()*(d(b/cut).ln()+2/L**2)
    if both:
        assert d(t1)*L-T.ln()>500
        a1=D(705826855601605591342216499143)
        base=pointwise*density/(U*T)*L**2*(a1*((d(t1)-D('.5'))*L).exp()+A/2*((d(t2)-D('.5'))*L).exp())
    if variant=='mean':
        assert d((ts-b)/2)>=D('.08') and L>=1000
        near=pointwise*D('1.003')**2/(2*U)*((d(ts)-D('.5'))*L).exp()*(mean_square+2*(sel(b)/upper_eg)**2/L**2)
    AP=base+near
    print('depths, base, Selberg AP',depths,base,near)
    terms=costs(L)
    weighted_blocks=(1/D(3)-(D('.304')+d(a))/2)*L/ell+D('1.5')
    short_prime_sum=(D('.5')+(-(d(b)-d(a))*L/2).exp())/(1-(-ell/2).exp())
    terms[1]*=short_prime_sum/weighted_blocks*D('.502')**4
    if L0<=1700:
        # Raise the conductor cutoff; recover the X^(-1/4) dependence per block.
        old,new=D('.065'),D('.0663')
        j0,j1=1+D(2).ln()+old*L,1+D(2).ln()+new*L
        def invtail(j):return j**D('3.5')/(1-D(2)**(-D(5)/9+D('3.5')/j))
        terms[3]*=invtail(j1)/invtail(j0)*(-5*(new-old)*L/9).exp()
        terms[4]*=((1+new*L)/(1+old*L))**2*(2*(new-old)*L).exp()
        long_prime_sum=(1+D('.5')*((d(b)-1/D(3))*L/4).exp())/(1-(-ell/4).exp())
        terms[4]*=long_prime_sum/weighted_blocks
    if L0<=1650:
        terms=factorial_costs(L, '6.3') if variant=='cross' else factorial_costs(L)
    if middle_t:
        sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'008'))
        from r06_middle import costs as middle_costs
        terms=middle_costs(L,middle_t,b=str(d(b)))
    rectangle=sum(terms); net=m0-m1-m2-m3-AP-rectangle-D('1e-6')
    print('lower, ordinary upper, one-middle half, all-large:',m0,m1,m2,m3)
    print('AP, weighted Selberg rectangle, support slacks, net:',AP,rectangle,cap,net)
    assert min(cap[:3])>0 and cap[-1]>=0 and wmax/ax<D('2.3') and d((ts-b)/2)*L>40 and d(t3)/2<d(b)
    return net

if __name__=='__main__':
    endpoint=int(sys.argv[1]) if len(sys.argv)>1 else 1750
    variant=sys.argv[2] if len(sys.argv)>2 else 'standard'
    middle_t=sys.argv[3] if variant in ('middle','tuned','mean') else None
    assert budget(endpoint,short=(endpoint<1800),variant=variant,middle_t=middle_t)>0
