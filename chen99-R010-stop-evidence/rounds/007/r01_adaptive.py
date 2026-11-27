"""Majorize every retained large Rosser coefficient by a positive bin convolution."""
from decimal import Decimal as D, getcontext, ROUND_CEILING
from functools import lru_cache
from math import isqrt
getcontext().prec=55
T=1500000
LN=D(T).ln()
EPS=D('.000047127')
UNIT=1<<70
DEN=1<<58

def up(q):
    return int(q.to_integral_value(rounding=ROUND_CEILING))

@lru_cache(None)
def finite_choices():
    # (log maximum actual support, upper error, lower error); never assume
    # monotonicity of weights in their nominal level.
    values=[]
    known={
       32:(199633788906805874,236520386771039876),40:(106689970096173718,101250322125009298),
       48:(43355213605206762,42397153544478318),56:(15098041943477535,15766473673090012),
       64:(4963329707800979,4871297387036510),106:(3494773969308,3519788237757),
       72:(1451170582902130,1433307675599878),75:(889507203288884,892375213805850),
       78:(538539782748017,546580397460308),84:(196489128975557,198219575088899),
       88:(98059807596530,97686554911670),94:(33467983575835,33133577174148)}
    for k,(a,b) in known.items():
        cap=D(k)*LN/16+(D(3)/25).ln()
        values.append((cap+D('1e-30'),D(a)/DEN,D(b)/DEN))
    direct={68:(2225962140896633,2302031666778995),69:(1915355452500366,1978257983606597),
            70:(1632829948078028,1681741834786866),89:(63997621777349,64392155033086),
            90:(53197400200463,53692534554476),91:(43994435031146,44510871549259)}
    for k,(a,b) in direct.items():
        values.append((D(k)*LN/16+D('1e-30'),D(a)/DEN,D(b)/DEN))
    # An exact sieve on the first few primes provides an alternative upper
    # envelope for small allowance. Its lower companion is identically zero.
    # Compute upper bound to tail Euler product from all primes once.
    primes=bytearray([1])*(T+1)
    for p in range(2,isqrt(T)+1):
        if primes[p]:primes[p*p::p]=bytes((T-p*p)//p+1)
    Q=1<<85
    val=Q
    for p in range(3,T+1,2):
        if primes[p]: val=(val*(p-1)+p-3)//(p-2)
    total=D(val)/Q
    mincap=D(0); V=D(1)
    values.append((D(0),total-1+D('1e-35'),D(1)))
    for p in range(3,1001,2):
        if not primes[p]:continue
        mincap+=D(p).ln()
        if mincap>D(93): break
        V*=D(p-2)/(p-1)
        values.append((mincap+D('1e-30'),total*V-1+D('1e-35'),D(1)))
    return values

@lru_cache(16384)
def eta(cap,upper):
    return min(row[1 if upper else 2] for row in finite_choices() if row[0]<=cap)

def bounds(zlog, dlog, hlog, upper, step=D('.5'), guaranteed=None, count_support=False):
    # zlog=log z_outer, dlog=maximum log(D/q) in this q-bin,
    # hlog=minimum log(H/q). Integer mass upper bounds with fixed denominator.
    # Tail beyond the actual support is impossible, even when bin relaxation
    # would allow it. Truncate labels only if the lower product bound exceeds it.
    bins=[]
    for k in range(int(LN/step)+1,up(zlog/step)+1):
        lo=max(LN,(k-1)*step); hi=min(zlog,k*step)
        if hi<=lo:continue
        m=(hi/lo).ln()+(1+EPS).ln()+D('1e-32')
        bins.append((k,lo,m))
    # True log sum is >= label * step / factor.
    factor=1+step/LN
    logmax=dlog-LN
    if not upper: logmax=max(logmax,zlog) # single lower coefficient.
    if guaranteed is None: guaranteed=hlog-logmax-D('1e-27')
    assert guaranteed>=0, guaranteed
    maxB=up(logmax*factor/step)
    states=[{0:UNIT},{}]
    for k,lo,m in reversed(bins):
        nxt=[dict(w) for w in states]
        im=up(UNIT*m)
        cut=up((dlog+D('1e-28')-3*lo)*factor/step)
        for pari,entries in enumerate(states):
            for B,wm in entries.items():
                add=wm; check=pari
                for j in range(1,(maxB-B)//k+1):
                    old=B+(j-1)*k
                    check^=1
                    if check==int(upper) and old>=cut: break
                    add=(add*im+j*UNIT-1)//(j*UNIT)
                    newbin=old+k
                    out=nxt[check]
                    out[newbin]=out.get(newbin,0)+add
        states=nxt
    # Use actual support even for bins that extend past it.
    vals=[]
    density=D(0)
    for pari,entries in enumerate(states):
        med_upper=(pari==0) if upper else (pari==1)
        acc=D(0)
        for B,wm in entries.items():
            cap=max(guaranteed,hlog-B*step-D('1e-28'))
            acc+=D(wm)/UNIT*eta(cap,med_upper)
            if count_support:
                # d<=exp(B*step); finite support <=min(exp(93),H/d).
                logratio=min(D(0),D('84.233')+B*step-hlog,
                             D('14.483')+(B*step-hlog)/4)
                density+=D(wm)/UNIT*logratio.exp()
        vals.append(acc)
    norm=(1+EPS)*zlog/LN  # 1/V_large
    out=[v*norm+D('1e-24') for v in vals]
    return (out,density+D('1e-22')) if count_support else out

if __name__=='__main__':
    from argparse import ArgumentParser
    parser=ArgumentParser()
    parser.add_argument('--counts',action='store_true')
    args=parser.parse_args()
    for L in map(D,(500,1000)):
        if args.counts:
            for beta in map(D,('3.4','3','2.7')):
                values,r=bounds(D('.093')*L,D('.474')*L,L/2-beta*L.ln(),
                                False,step=D('.5'),count_support=True)
                ap=r*D('.213')/D('.74')*L**(3-beta)
                print(L,beta,'finite',sum(values),'density',r,'ordinary AP',ap,flush=True)
            continue
        a=D('.093'); b=D('.304'); beta=D('3.4'); z=a*L
        for name,q,zz,upper,bb in [('A',0,z,False,beta),('Aq-low',a*L,z,True,beta),
            ('Aq-mid',(a+b)*L/2,z,True,beta),('Aq-high',b*L,z,True,beta),
            ('B',0,b*L,True,D(4))]:
            d=D('.474')*L-q
            h=L/2-bb*L.ln()-q
            out=bounds(zz,d,h,upper,step=D(1))
            print(L,name,*map(float,out),'total',float(sum(out)),flush=True)
