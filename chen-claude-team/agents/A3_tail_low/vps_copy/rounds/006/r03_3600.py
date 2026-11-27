"""Main terms and finite corrections for two switched triple regions."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'005'))
from r03_higher import D,Q,high,low,d,upper_eg

def certificate(L0=3600):
    L=D(L0);a=Q(93,1000);b=Q(304,1000);third=Q(1,3)
    small=L0==3000
    al=[Q(i,10000) for i in ((321,213,284) if small else (267,210,271))]
    t1,t,t3=[Q(1,2)-x for x in al]
    betas=[D(s) for s in (['3.6','2','4'] if small else ['3.5','3.4','5.4'])]
    gaps=[D(x)/(1<<58) for x in [33467983575835,33133577174148,1451170582902130,538539782748017]]
    e0,el,em,eb=gaps;eps=D('.000047127');v=D('1e-10');delta=D('.001') if small else D('.003');h=(1+delta).ln();U=D('.74')
    H=D('1e-10')
    n=4096
    s=t1/a
    def ec(s):
        if s<=2:return D(1)
        if s<=3:return (2-d(s)).exp()
        return 3*(2-d(s)).exp()/d(s)
    M0=(1-v)/d(a)*((1+e0)*(low(s)-108*eps*ec(s))-(e0+el)*(high(s,s)+106*eps*ec(s)))-H
    I=0
    wi=(b-a)/n
    for j in range(n):
        l,r=a+j*wi,a+(j+1)*wi
        slo,shi=(t-r)/a,(t-l)/a
        I+=d(wi/l)*(high(slo,shi)+106*eps*ec(slo))
    k=(t-b)/a
    M1=(1+em)*(1+2/L)*(1+v)/((1-D('1e-15'))*2*d(a))*(I+2*(high(k,k)+106*eps)/L**2)+H
    def switch(lo,hi,alllarge):
        width=(hi-lo)/n
        C=0
        for j in range(n):
            u=lo+j*width
            v0=u if alllarge else b
            C+=d(width/(u*(1-u)))*d((1-u-v0)/v0).ln()
        # Both the lower- and upper-end overhangs fit the same bound.
        return (1+eb)*(1+v)*(2*upper_eg/d(t3)+106*eps/d(b))*(1+delta)*(1+4/L)*(
            C+2/L**2+(d(hi/lo).ln()+2/L**2)*(24*h/L+8/L**2))+H
    M2=switch(a,b,False)/2
    M3=switch(b,third,True)
    Rect=3*(36*(1+delta).sqrt()/(U*h)*L**(3-betas[2])+13*(1+delta)/(U*h)*L**5*(-d(a)*L/6).exp())+H
    AP=D('.195')/U*(L**(3-betas[0])+L**(3-betas[1])/2)+H
    if small:
        from math import isqrt,prod
        ps=[p for p in range(2,1001) if all(p%q for q in range(2,isqrt(p)+1))]
        wheel=prod(ps);totient=prod(p-1 for p in ps)
        assert 100000*totient < 8097*wheel and D(wheel).ln()<957
        assert d(t)*L-D(1500000).ln()>1000
        Rect=D('.000107')
        acc=D(64207011588780900912692)
        AP=D('.195')/U*L**(3-betas[0])+D('.195')*D('.082')*acc/(2*U*1500000)*L**3*(-d(al[1])*L).exp()+H
    supports=[d(aa)*L-be*L.ln()-(D(3)/25).ln()-(D(kk)/16-1)*D(1500000).ln() for aa,be,kk in zip(al,betas,(94,72,78))]
    net=M0-M1-M2-M3-AP-Rect-H
    for title,val in zip(('M0','M1','M2','M3','AP','rectangle','support1','support2','support3','net'),[M0,M1,M2,M3,AP,Rect]+supports+[net]):print(title, val)
    assert a+3*b>=1 and min(supports)>0 and net>(D('.015') if small else D('.020'))
if __name__=='__main__':certificate(int(sys.argv[1]) if len(sys.argv)>1 else 3600)
