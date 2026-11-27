"""Adjoint positive sieve: all choices of the split c from one certified table."""
from argparse import ArgumentParser
from functools import lru_cache
from r01_jointcost import D,LN,weights,support_menus,level_floors,gm_multiplier
from r01_jointcost import endpoint_guard
from r01_adaptive import EPS,up
BITS=64; UNIT=1<<BITS; LANE=192; BASE=1<<LANE

def upper_table(S,S1,a,t,step,triangle=False,ap_constant=None,local=False,dense=False,wide=False,signed=False,bonf=False,poly=False,extra_price=None):
    assert not signed or wide
    floorT=LN*S/S1
    z=a*S;dlog=t*S;logmax=dlog-floorT;qlo=z
    nmax=int((logmax-qlo)/floorT+D('1e-28'))
    xmax=up(logmax/step+D('1e-28'))
    lanes=xmax+nmax+2
    ones=((1<<(LANE*lanes))-1)//(BASE-1)
    rounding=ones*(UNIT-1)
    result_mask=ones*((1<<90)-1)
    bound_mask=ones*((1<<154)-1)
    menus=support_menus(weights(True,dense,bonf,poly))
    base,base2=level_floors(S,S1,t)
    assert base>0
    norm=(1+EPS)*z/floorT
    guard=endpoint_guard(S,D('1e-9'))
    main_scale=(1+guard)*(1+2/S)*norm/(2*a)
    if triangle:main_scale/=2
    if ap_constant is None:ap_constant=D('.281') if triangle else D('1.675')
    ap_scale=ap_constant/(2*D('.74'))
    if wide: assert triangle and ap_constant==D('.269') and S*D('.093')>LN and a>=D('.093')
    @lru_cache(None)
    def terminal(B,medupper):
        x=D('.5')-B*step/S
        hard=max(min(x*S,x*S1),base)-D('1e-26')
        net=max(min(x*S,x*S1)-2*S1.ln(),base2)-D('1e-26')
        price=ap_scale*(-net).exp()
        ceiling=hard+S/2 if wide else hard
        value=min(main_scale*err+price*count*
                  (gm_multiplier(cap-hard,S,S1,signed) if wide else 1)
                  for cap,err,count in menus[medupper] if cap<=ceiling)
        if extra_price is not None:
            value=min(value,extra_price(B,medupper))
        return up(UNIT*(value+D('1e-28')))
    even=sum(terminal(B,True)<<(LANE*B) for B in range(lanes))
    odd=sum(terminal(B,False)<<(LANE*B) for B in range(lanes))
    states=[even if n%2==0 else odd for n in range(nmax+1)]
    tighter=[(D(5000000).ln(),D('.000024261')),(D(3500000).ln(),D('.000033310')),(D(2000000).ln(),D('.000042861'))]
    for k in range(int(floorT/step)+1,up(z/step)+1):
        lo=max(floorT,(k-1)*step);hi=min(z,k*step)
        if hi<=lo:continue
        size=(hi/lo).ln()
        mass=size+(1+EPS).ln()
        if local:
            for limit,err in tighter:
                if lo>limit+D('1e-24'):
                    mass=size+(1+err).ln()
                    break
            if lo>=22:
                delta=lambda x:D('.12')*x*(-x/2).exp()
                mass=min(mass,(size+delta(lo)+delta(hi))/(1-(-lo).exp()))
        im=up(UNIT*(mass+D('1e-32')))
        cut=up((dlog-3*lo+D('1e-28'))/step)
        nxt=[w<<BITS for w in states]
        c=UNIT
        assert nmax<64 and im<2*UNIT
        for j in range(1,nmax+1):
            c=(c*im+j*UNIT-1)//(j*UNIT)
            shift=j*k
            if shift>=lanes:break
            for n in range(nmax-j+1):
                ceiling=xmax+n+j+2-shift
                last=j if (n+j)%2 else j-1
                if last:
                    ceiling=min(ceiling,cut+n+1-(last-1)*(k-1))
                if ceiling<=0:continue
                src=(states[n+j]>>(LANE*shift))&((1<<(LANE*ceiling))-1)
                nxt[n]+=c*src
        for n,v in enumerate(nxt):
            assert not ((v+rounding)&~bound_mask)
            states[n]=((v+rounding)>>BITS)&result_mask
    return [D((states[0]>>(LANE*B))%BASE)/UNIT for B in range(lanes)]

def integral(profile,S,lo,hi,step):
    assert hi>lo
    out=D(0)
    for j in range(int(lo/step)+1,up(hi/step)+1):
        left=max(lo,(j-1)*step);right=min(hi,j*step)
        if left>=right:continue
        mass=((right/left).ln()+2/S**2)/(1-(-lo).exp())+D('1e-30')
        out+=profile[j]*mass
    return out+D('1e-21')

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('lo',type=D);p.add_argument('hi',type=D)
    p.add_argument('--t',type=D,default=D('.484'))
    p.add_argument('--a',type=D,default=D('.093'))
    p.add_argument('--step',type=D,default=D('.35'))
    p.add_argument('--triangle',action='store_true')
    p.add_argument('--K',type=D)
    args=p.parse_args()
    V=upper_table(args.lo,args.hi,args.a,args.t,args.step,args.triangle,args.K)
    for c in map(D,('.16','.17','.18','.19','.20','.205','.21','.215','.22','.23','.24')):
        print(c,integral(V,args.lo,args.a*args.lo,c*args.lo,args.step),flush=True)
