"""Packed positive q-band sieve with exact prefix length and support density."""
from r01_adaptive import D,LN,EPS,UNIT,up,eta
LANE=192
RADIX=1<<LANE
BITS=70

def budget(zlog,dlog,hlog,upper,step=D('.5'),guaranteed=None,qrange=None,L=None,scale_band=None,optimizer=None):
    floorT=LN
    if scale_band is not None:
        Llo,Lhi,beta=scale_band
        floorT=LN*Llo/Lhi
        logHhi=beta*Lhi.ln()
    logmax=max(dlog-floorT,zlog) if not upper else dlog-floorT
    if guaranteed is None: guaranteed=hlog-logmax-D('1e-27')
    assert guaranteed>=0
    extra=int(qrange is not None)
    minq=qrange[0] if extra else D(0)
    nmax=int((logmax-minq)/floorT+D('1e-28'))
    xmax=up(logmax/step+D('1e-28'))
    lanes=xmax+nmax+extra+1
    ones=((1<<(LANE*lanes))-1)//(RADIX-1)
    lane_mask=ones*((1<<90)-1)
    rnd=ones*(UNIT-1)
    limit=ones*((1<<160)-1)
    init=UNIT
    if extra:
        qlo,qhi=qrange
        assert L is not None and floorT<qlo<qhi<logmax
        init=0
        for j in range(int(qlo/step)+1,up(qhi/step)+1):
            lo=max(qlo,(j-1)*step); hi=min(qhi,j*step)
            if hi<=lo:continue
            qmass=((hi/lo).ln()+2/L**2)/(1-(-qlo).exp())+D('1e-30')
            init+=up(qmass*UNIT)<<(LANE*j)
    states=[init]+[0]*nmax
    for k in range(up(zlog/step),int(floorT/step),-1):
        lo=max(floorT,(k-1)*step);hi=min(zlog,k*step)
        if hi<=lo: continue
        im=up(UNIT*((hi/lo).ln()+(1+EPS).ln()+D('1e-32')))
        cut=up((dlog-3*lo+D('1e-28'))/step)
        dest=[x<<BITS for x in states]
        assert nmax<64 and im<2*UNIT
        c=UNIT
        for j in range(1,nmax+1):
            c=(c*im+j*UNIT-1)//(j*UNIT)
            if j*k>lanes-1: break
            for n in range(nmax-j+1):
                if not states[n]: continue
                bound=xmax+n+j+extra-j*k+1
                last=j if (n+j)%2==int(upper) else j-1
                if last:
                    bound=min(bound,cut+n+extra-(last-1)*(k-1))
                if bound<=0: continue
                mask=(1<<(LANE*bound))-1
                src=states[n]&mask
                if src:
                    dest[n+j]+=(src*c)<<(LANE*j*k)
        for n,x in enumerate(dest):
            assert not ((x+rnd)&~limit)
            states[n]=((x+rnd)>>BITS)&lane_mask
    norm=(1+EPS)*zlog/floorT
    loss=rho=D(0)
    selected_main=selected_ap=D(0)
    for B in range(lanes):
        cap=max(guaranteed,hlog-B*step-D('1e-28'))
        if scale_band is not None:
            x=D('.5')-B*step/Llo
            cap=max(guaranteed,min(x*Llo,x*Lhi)-logHhi-D('1e-27'))
            logr=min(D(0),D('84.233')-cap,D('14.483')-cap/4)
        else:
            logr=min(D(0),D('84.233')+B*step-hlog,D('14.483')+(B*step-hlog)/4)
        lr=logr.exp()
        for parity in (0,1):
            mass=sum((state>>(LANE*B))%RADIX for state in states[parity::2])
            if not mass:continue
            medupper=(parity==0) if upper else (parity==1)
            if optimizer is not None:
                main_term,ap_term=optimizer(B,medupper,norm)
                selected_main+=D(mass)/UNIT*main_term
                selected_ap+=D(mass)/UNIT*ap_term
            loss+=D(mass)/UNIT*eta(cap,medupper)
            rho+=D(mass)/UNIT*lr
    if optimizer is not None:
        return selected_main+D('1e-22'),selected_ap+D('1e-22')
    return norm*loss+D('1e-22'),rho+D('1e-22')

if __name__=='__main__':
    L=D(1000);q=D('.21')
    print(*budget(D(93),(D('.474')-q)*L,(D('.5')-q)*L-3*L.ln(),True))
