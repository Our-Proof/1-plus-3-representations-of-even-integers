"""Sufficient five-cost test for the tapered two-range Chen budget at L=1000."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'005'))
from r03_higher import D,Q,d,low,high,upper_eg

L=D(1000); a,b=Q('.093'),Q('.314'); third=Q(1,3)
t1=t2=Q('.474'); ts=Q('.486'); n=2048
delta=D('.001'); ell=(1+delta).ln(); eps=D('.000047127'); eta1=D('.001664')
T=D(1000); rho=(T+1)/(T+2)*(1-2*(-L).exp())
U=D('.74'); v=D('1e-10')

def correction(s):
    return D(1) if s<=2 else (2-d(s)).exp()*(3/d(s) if s>=3 else 1)


def compute(cut,t3):
    cut=Q(cut); t3=Q(t3); s=t1/a
    m0=(1-v)/d(a)*(low(s)-108*eps*correction(s)-eta1)
    ymax=d((ts-cut)/2); finite=(max(D(0),ymax-d(a))+5/L)/(d(a)*L)**2
    def sel(x):
        w=d((ts-x)/2); excess=(w+5/L)*(w/d(a)).ln()-(w-d(a)) if w>d(a) else D(0)
        return upper_eg/(w+D('1.26')/L-(1+D('1e-12'))*(excess+finite))
    old=new=D(0);cs=[D(0),D(0)]
    for j in range(n):
        x=a+(cut-a)*j/n; y=a+(cut-a)*(j+1)/n
        lo,hi=(t2-y)/a,(t2-x)/a
        old+=d((y-x)/x)*(high(lo,hi)+106*eps*correction(lo))
        x=cut+(b-cut)*j/n; y=cut+(b-cut)*(j+1)/n
        new+=d((y-x)/x)*sel(y)
        for k,(ll,rr) in enumerate(((a,b),(b,third))):
            x=ll+(rr-ll)*j/n; v0=max(b,x)
            cs[k]+=d((rr-ll)/n/(x*(1-x)))*d((1-x-v0)/v0).ln()
    k=(t2-cut)/a
    m1=((1+v)/d(a)*(old+2*(high(k,k)+106*eps*correction(k))/L**2)+new+2*sel(b)/L**2)/(2*(1-D('1e-15')))
    def triple(c,ll,rr):
        return (1+delta)*(rho+4/L+delta/(1+delta)/(T+2)+D('1e-30'))*2*upper_eg/(d(t3)+D('2.52')/L)*(c+2/L**2+(d(rr/ll).ln()+2/L**2)*(24*ell/L+8/L**2))
    ms=triple(cs[0],a,b)/2+triple(cs[1],b,third)
    gm=D('1.675'); ordinary_ap=gm/U*D('1.5')*L**D('-1.4')
    # U_N<10, |lambda|_1<=e R/G, U_N G >= e^{-gamma} L W.
    wmin=upper_eg/sel(b)
    large_ap=gm*D('2.719')**2*D(10)*upper_eg**2/(2*wmin**2)*((d(ts)-D('.5'))*L).exp()*(d(b/cut).ln()+2/L**2)
    before=rho*(m0-m1)-ms-ordinary_ap-large_ap-D('1e-6')
    print(str(cut),str(t3),'m0',m0,'m1',m1,'switch',ms,'ordinaryAP',ordinary_ap,large_ap,'balance',before)
    return before

if __name__=='__main__':
    for cc in ('.175','.19','.20','.215','.225'):
        compute(cc,'.46')
