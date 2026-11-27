"""Tighter positive binning indexed by the exact prefix length as well as log size."""
from r01_adaptive import D,T,LN,EPS,UNIT,up,eta
from math import isqrt

def budget(zlog,dlog,hlog,upper,step=D('.5'),guaranteed=None):
    logmax=max(dlog-LN,zlog) if not upper else dlog-LN
    if guaranteed is None: guaranteed=hlog-logmax-D('1e-27')
    assert guaranteed>0
    maxn=int(logmax/LN+D('1e-28'))
    states=[{0:UNIT}]+[{} for _ in range(maxn)]
    for k in range(up(zlog/step),int(LN/step),-1):
        lo=max(LN,(k-1)*step);hi=min(zlog,k*step)
        if hi<=lo:continue
        im=up(UNIT*((hi/lo).ln()+(1+EPS).ln()+D('1e-32')))
        next_states=[s.copy() for s in states]
        cut=up((dlog-3*lo+D('1e-28'))/step)
        xmax=up(logmax/step+D('1e-28'))
        for n,row in enumerate(states):
            for B,wm in row.items():
                add=wm
                for j in range(1,maxn-n+1):
                    oldB=B+(j-1)*k
                    if (n+j)%2==int(upper) and oldB-(n+j-1)>=cut: break
                    newB=oldB+k
                    if newB-(n+j)>xmax: break
                    add=(add*im+j*UNIT-1)//(j*UNIT)
                    dest=next_states[n+j]
                    dest[newB]=dest.get(newB,0)+add
        states=next_states
    norm=(1+EPS)*zlog/LN
    loss=density=D(0)
    for n,row in enumerate(states):
        medupper=(n%2==0) if upper else (n%2==1)
        for B,w in row.items():
            cap=max(guaranteed,hlog-B*step-D('1e-28'))
            loss+=D(w)/UNIT*eta(cap,medupper)
            lr=min(D(0),D('84.233')+B*step-hlog,D('14.483')+(B*step-hlog)/4)
            density+=D(w)/UNIT*lr.exp()
    return norm*loss+D('1e-22'),density+D('1e-22')

if __name__=='__main__':
    L=D(1000)
    for q in map(D,('.21','.15','0')):
        eta0,frac=budget(D('.093')*L,(D('.474')-q)*L,(D('.5')-q)*L-D(3)*L.ln(),q>0)
        print(q,eta0,frac,flush=True)
