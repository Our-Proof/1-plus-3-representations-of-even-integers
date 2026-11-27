"""Triangle and signed principal-character error, independently costed on two closed boxes."""
from decimal import Decimal as D
from r04_endpoints import shell,terms
from r04_endpoint_scalars import E, U, a, delta, ell, qcut, zero, ros, integrate

def run(l,r,s,t,tax,extended=True):
    L,R,ts,t,fee=map(D,(l,r,s,t,tax))
    b=D('.324'); tm=D('.484'); A=D('1.60'); v=D('1e-8')
    gain=D('1.26')/R
    def w(x):
        u=(ts-x)/2; umax=(ts-qcut)/2
        loss=(u+A/L)*(u/a).ln()-(u-a) if u>a else 0
        finite=(max(0,umax-a)+A/L)/(a*L)**2
        return u+gain-(1+D('1e-12'))*(loss+finite)
    low,edge=ros(tm)
    high=integrate(qcut,b,lambda x,y:E/(x*w(y)))
    m0=(D('.5')-D('1e-14'))*(1-v)*zero
    m1=D('.5')/(2*(1-D('1e-15')))*((1+v)/a*(low+2*edge/L**2)+high+2*E/(L**2*w(b)))
    coef=(1+delta)**2/(2*(1-2*(-L).exp()))*(1+D('1.59')/L)*2*E/(t+2*gain)
    switch=D(0)
    for x,y,weight in ((a,b,D('.5')),(b,D(1)/3,D(1))):
        val=integrate(x,y,lambda left,right:((1-left-max(left,b))/max(left,b)).ln()/(left*(1-left)))
        switch+=weight*coef*(val+2/L**2+((y/x).ln()+2/L**2)*(24*ell/L+8/L**2))
    aq=D('.269')*(1+D('.00458'))**2/(2*U)*((ts-D('.5'))*L).exp()*(integrate(qcut,b,lambda x,y:1/(x*w(y)**2))+2/(L*w(b))**2)
    raw,rest=terms(L,t,True,b,extended)
    f_left,j0=shell(L,L,t,A,True,extended)
    f_mix,j1=shell(L,R,t,A,True,extended)
    rect0=raw*f_left+rest;rect1=raw*f_mix+rest
    net=m0-m1-switch-aq-rect1-fee-D('1.01e-6')
    print(l,r,'m0,m1,switch,Aq,rect-left,rect-mixed,tax,net',*(f'{x:.14g}' for x in (m0,m1,switch,aq,rect0,rect1,fee,net)),'eligible chosen shells',j0,j1,flush=True)
    assert net>0
if __name__=='__main__':
    run(550,575,'.4885','.4508','.06561046')
    run(575,600,'.4886','.4518','.05978719')
    run(550,575,".4885",".448",".05207648",False)
    run(575,600,".4886",".448",".05978719",False)
