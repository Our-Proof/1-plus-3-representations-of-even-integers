"""Certificates for full closed L-bands with one positive initial distinguished prime."""
from r01_packed import budget
from r01_adaptive import D,LN
def certify(lo,hi,c,beta,step=D('.5')):
    a,t=D('.093'),D('.474')
    h=lo/2-beta*lo.ln()
    base=(D('.5')-t)*lo-beta*lo.ln()+LN-D('1e-24')
    assert D('.5')-t>beta/lo and beta>=2
    m,r=budget(a*hi,t*hi,h,True,step=step,guaranteed=base,qrange=(a*lo,c*hi),L=lo)
    main=m*(1+2/lo)*D('1.000002')/(2*a)
    ap=r*D('1.675')*lo**(2-beta)/(2*D('.74'))
    return main,ap
if __name__=='__main__':
    for lo,hi in [(500,510),(750,760),(990,1000),(1000,1010)]:
        print(lo,hi,*certify(D(lo),D(hi),D('.22'),D('2.1')),flush=True)
