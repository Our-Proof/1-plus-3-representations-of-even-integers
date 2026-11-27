"""2000 endpoint using the exact Selberg L1 coefficient identity."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'005'))
from r03_higher import D,Q,d,low,high,upper_eg
from r06_selberg import costs


def budget(L0=2000, short=False):
    L=D(L0); ceiling=D(1900); a,b,cut=map(Q,('.093','.314','.212'))
    betas=[D(x) for x in ('3.82','1.85','2.09','8')]
    T=D(1500000)
    depths=[D('.5')-((D('.12').ln()+(D(k)/16-1)*T.ln() if k else D(0))+be*L.ln()+D('.04'))/L
            for k,be in zip((94,72,0,0),betas)]
    t1,t2,ts,t3=map(Q,depths)
    eps,v,U=D('.000047127'),D('1e-10'),D('.74')
    eta,neg,medium=[D(n)/(1<<58) for n in (33467983575835,33133577174148,1451170582902130)]
    delta=D('.001'); ell=(1+delta).ln(); n=4096
    def correction(s):
        return D(1) if s<=2 else ((2-d(s)).exp() if s<=3 else 3*(2-d(s)).exp()/d(s))
    lower_count=1+1/ceiling-D('1e-10') if short else D(1)
    upper_count=1+1/L+4/L**2 if short else 1+2/L
    gain=D('1.26')/ceiling if short else D(0)
    density=D('.041') if short else D('.082')
    s=t1/a
    m0=lower_count*(1-v)/d(a)*((1+eta)*(low(s)-108*eps*correction(s))-(eta+neg)*(high(s,s)+106*eps*correction(s)))
    wmax=d((ts-cut)/2); ax=d(a)
    finite=(max(D(0),wmax-ax)+5/L)/(ax*L)**2
    def sel(x):
        w=d((ts-x)/2)
        excess=(w+5/L)*(w/ax).ln()-(w-ax) if w>ax else D(0)
        return upper_eg/(w+gain-(1+D('1e-12'))*(excess+finite))
    sums=[D(0)]*4
    for j in range(n):
        p=a+(cut-a)*j/n; q0=a+(cut-a)*(j+1)/n
        slo,shi=(t2-q0)/a,(t2-p)/a
        sums[0]+=d((q0-p)/p)*(high(slo,shi)+106*eps*correction(slo))
        p=cut+(b-cut)*j/n; q0=cut+(b-cut)*(j+1)/n
        sums[1]+=d((q0-p)/p)*sel(q0)
        for i,(lo,hi) in enumerate(((a,b),(b,Q(1,3)))):
            p=lo+(hi-lo)*j/n; w=max(b,p)
            sums[2+i]+=d((hi-lo)/n/(p*(1-p)))*d((1-p-w)/w).ln()
    k=(t2-cut)/a
    m1=upper_count/(2*(1-D('1e-15')))*((1+medium)*(1+v)/ax*(sums[0]+2*(high(k,k)+106*eps*correction(k))/L**2)+sums[1]+2*sel(b)/L**2)
    def triple(C,x,y):
        return (1+delta)*(1+4/L)*2*upper_eg/(d(t3)+2*gain)*(C+2/L**2+(d(y/x).ln()+2/L**2)*(24*ell/L+8/L**2))
    m2=triple(sums[2],a,b)/2; m3=triple(sums[3],b,Q(1,3))
    T=D(1500000); A=D(42903300784599412480693)
    cap=[(D('.5')-d(t))*L-be*L.ln()-(D('.12').ln()+(D(k0)/16-1)*T.ln() if k0 else D(0)) for t,be,k0 in zip((t1,t2,ts,t3),betas,(94,72,0,0))]
    from math import isqrt,prod
    ps=[p for p in range(3,2001,2) if all(p % i for i in range(3,isqrt(p)+1,2))]
    assert 1000*prod(p-1 for p in ps if p>100)<1637*prod(p-2 for p in ps if p>100)
    assert 1000*prod(p*(p-2)+2 for p in ps if p<=100)<2133*prod(p*(p-2) for p in ps if p<=100)
    assert D('2.133')*(1/D(99)).exp()<D('2.16')
    assert D('1.637')*(L/(1998*D(2000).ln())).exp()/4<D('.47')
    assert d((ts-b)/2)*L>150
    assert D('.087') < upper_eg/sel(b)
    base=D('.195')/U*(L**(3-betas[0])+density*A/(2*T)*L**3*((d(t2)-D('.5'))*L).exp())
    near=D('.195')*D('2.17')**2*D('.47')/(2*D('.74')**3*D('.087')**2)*L*((d(ts)-D('.5'))*L).exp()*(d(b/cut).ln()+2/L**2)
    AP=base+near
    print('depths, base, Selberg AP',depths,base,near)
    terms=costs(L)
    if short:
        weighted_blocks=(D('.304')/(-2)-D('.093')/2+1/D(3))*L/ell+D('1.5')
        summed_blocks=(D('.5')+(-(d(b)-d(a))*L/2).exp())/(1-(-ell/2).exp())
        terms[1]*=summed_blocks/weighted_blocks
    rectangle=sum(terms); net=m0-m1-m2-m3-AP-rectangle-D('1e-6')
    print('lower, ordinary upper, one-middle half, all-large:',m0,m1,m2,m3)
    print('AP, weighted Selberg rectangle, support slacks, net:',AP,rectangle,cap,net)
    assert min(cap)>0 and wmax/ax<D('2.3') and d((ts-b)/2)*L>40 and d(t3)/2<d(b)
    return net

if __name__=='__main__':
    endpoint=int(sys.argv[1]) if len(sys.argv)>1 else 2000
    assert budget(endpoint,short=(endpoint<1900))>0
