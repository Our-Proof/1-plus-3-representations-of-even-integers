"""Choose a prospective finite sieve policy in double precision, verify its complete price in Decimal."""
from math import exp
from functools import lru_cache
from decimal import Decimal as D
from pathlib import Path
import r01_meanprice as mean
import r01_jointcost as joint
import r01_reverse as reverse
from r01_adaptive import EPS
from r01_qsum import price as abel

@lru_cache(None)
def options(upper):
    menus=joint0(joint.weights(True,True,True))
    w=[(*v,D(1)) for v in menus[upper]]
    if WHEEL_TAIL:
        data=Path(__file__).resolve().parents[1]/'008'/'r01_wheel.tsv'
        for line in data.read_text().splitlines():
            k,ep,em,Cp,Cm=map(int,line.split())
            cap=D(k)*joint.LN/16+(D(165)/169).ln()+D('1e-30')
            if upper:w.append((cap,D(ep)/(1<<58),D(4*Cp),D(1)))
            else:w.append((cap,D(em)/(1<<58),D(4*Cm),D(1)))
    if REFINED_COUNTS:
        lookup={}
        for line in Path(__file__).with_name('r01_supportmean.tsv').read_text().splitlines(keepends=True):
            if not line.endswith('\n'):continue
            k,C,fu,M,fl=line.split();cap=D(k)*joint.LN/16+(D(3)/25).ln()+D('1e-30')
            lookup[cap]=(D(C),D(fu),D(M),D(fl))
        for cap,ep,em,C,M in joint.weights(True,True,True):
            if cap not in lookup:continue
            Cp,fp,Cm,fm=lookup[cap]
            w.append((cap,ep,Cp,fp) if upper else (cap,em,Cm,fm))
    if upper:
        w.extend(mean.rows())
        if TWOWINDOWS:w.extend(mean.two_rows())
        if SQUARES:w.extend(mean.square_rows())
    return [(v,tuple(map(float,v))) for v in w]

joint0=joint.support_menus
CAPGM=True
UNLIMITED=False
KINK=False
TWOWINDOWS=False
SQUARES=False
REFINED_COUNTS=False
WHEEL_TAIL=False
NORM=D('.74')

@lru_cache(None)
def quote(S,S1,a,t,step,B,upper,medupper):
    base,base2=joint.level_floors(S,S1,t)
    x=D('.5')-B*step/S
    h=max(min(x*S,x*S1),base)-D('1e-26')
    net=max(min(x*S,x*S1)-2*S1.ln(),base2)-D('1e-26')
    den=2 if upper else 1
    norm=(1+EPS)*a*S1/joint.LN
    main=(1+joint.endpoint_guard(S,D('1e-9')))*(1+2/S if upper else 1)*norm/(2*den*a)
    ap=D('.269')/(NORM*den)*(-net).exp()
    cutoff=h+S/2
    df,df1,hf,cutf,mainf,apf=map(float,(S,S1,h,cutoff,main,ap))
    def K(s): return max(.016,.269+.5375*max((s-hf)/df,(s-hf)/df1))/.269
    k0=K(0)
    best=None;bestval=float('inf')
    for v,(cap,e,C,f) in options(medupper):
        if not UNLIMITED and cap>cutf+1e-10:continue
        Q=k0+(K(cap)-k0)*f
        if KINK and 0<hf<cap:Q=min(Q,k0+(1.-k0)*cap*f/hf)
        if CAPGM: Q=min(1.,Q)
        if (w:=mainf*e+apf*C*Q)>=bestval:continue
        # Never select inadmissible row because of floating comparisons.
        if not UNLIMITED and v[0]>cutoff:continue
        best,bestval=v,w
    assert best is not None
    cap,e,C,f=best
    K0=joint.gm_multiplier(-h,S,S1,True)
    K1=joint.gm_multiplier(cap-h,S,S1,True)
    Q=K0+(K1-K0)*f
    if KINK and 0<h<cap:Q=min(Q,K0+(D(1)-K0)*cap*f/h)
    if CAPGM:Q=min(D(1),Q)
    return main*e+ap*C*Q+D('1e-21')

# The adaptive quote includes every old row. Replace the redundant built-in
# exhaustive menu in this process by a single admissible cap=0 fallback.
def minimal(rows):
    return {m:[(cap,err,count) for cap,err,count in u if cap==0]
            for m,u in joint0(rows).items()}

def costs(S,S1,step):
    a,c=D('.093'),D('.21')
    joint.support_menus=reverse.support_menus=minimal
    try:
        P=reverse.upper_table(S,S1,a,D('.492'),step,True,D('.269'),True,True,True,True,True,False,
            lambda B,m:quote(S,S1,a,D('.492'),step,B,True,m))
        yield 'upper',abel(P,a,c,S,step)
        v=joint.certify(S,S1,a=a,triangle=True,allcounts=True,step=step,t1=D('.496'),
                lower_only=True,ap_constant=D('.269'),dense=True,wide=True,signed=True,bonf=True,
                extra_price=lambda B,m:quote(S,S1,a,D('.496'),step,B,False,m))
        yield 'lower',sum(v)+D('1e-20')
    finally:
        joint.support_menus=reverse.support_menus=joint0

if __name__=='__main__':
    import sys
    S,S1,step=map(D,sys.argv[1:4])
    CAPGM='--uncapped' not in sys.argv
    UNLIMITED='--unlimited' in sys.argv
    KINK='--kink' in sys.argv
    TWOWINDOWS='--twowindows' in sys.argv
    SQUARES='--squares' in sys.argv
    REFINED_COUNTS='--refined-counts' in sys.argv
    WHEEL_TAIL='--wheel-tail' in sys.argv
    NORM=D('.74130') if '--tight-norm' in sys.argv else D('.74')
    assert CAPGM or not (KINK or UNLIMITED)
    for key,val in costs(S,S1,step):print(S,S1,step,key,val,flush=True)
