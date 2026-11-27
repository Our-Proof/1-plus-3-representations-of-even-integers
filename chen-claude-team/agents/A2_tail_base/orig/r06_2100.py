"""Upper sums for a 2100 candidate with a split Selberg A_q upper sieve."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'005'))
from r03_higher import D,Q,d,low,high,upper_eg
from r06_selberg import costs


def budget(L=2100, depths=('.45394','.47036','.48795','.47083'), short=False):
    L=D(L); ceiling=D(2100); a,b,cut=map(Q,('.093','.314','.217'))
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
    betas=[D(x) for x in ('.85','1.9','3.3','8')]; betas[0]+=3
    T=D(1500000); A=D(64207011588780900912692)
    cap=[(D('.5')-d(t))*L-be*L.ln()-(D('.12').ln()+(D(k0)/16-1)*T.ln() if k0 else D(0)) for t,be,k0 in zip((t1,t2,ts,t3),betas,(94,72,0,0))]
    AP=D('.195')/U*(L**(3-betas[0])+density*A/(2*T)*L**3*((d(t2)-D('.5'))*L).exp()+L**(3-betas[2])*(d(b/cut).ln()+2/L**2)/2)
    rectangle=sum(costs(L)); net=m0-m1-m2-m3-AP-rectangle-D('1e-6')
    print('lower, ordinary upper, one-middle half, all-large:',m0,m1,m2,m3)
    print('AP, weighted Selberg rectangle, support slacks, net:',AP,rectangle,cap,net)
    assert min(cap)>0 and wmax/ax<D('2.3') and d((ts-b)/2)*L>40 and d(t3)/2<d(b)
    return net

if __name__=='__main__':
    assert budget()>D('.01')
    assert budget(2000,('.45173','.46892','.48743','.46957'),True)>0
