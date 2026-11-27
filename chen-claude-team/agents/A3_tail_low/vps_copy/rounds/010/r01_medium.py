"""Direct first-failure tree on the entire finite medium-prime interval."""
from decimal import Decimal as D
from math import isqrt
from functools import lru_cache
from r01_verify import costs
from r01_jointcost import gm_multiplier,LN
from r01_jointcost import endpoint_guard
from r01_adaptive import EPS,up

UNIT=1<<62
T=1500000

@lru_cache(None)
def wheels():
    primes=[p for p in range(2,1201) if all(p%d for d in range(2,isqrt(p)+1))]
    product=phi=1
    choices=[]
    for size,p in enumerate(primes,1):
        product*=p;phi*=p-1
        choices.append((D(phi)/(2*product),D((1<<(size+1))+size)))
    return choices

def cd(n,d):
    return (n+d-1)//d

@lru_cache(None)
def blocks(step,top):
    P=bytearray([1])*(T+1)
    for p in range(2,isqrt(T)+1):
        if P[p]:P[p*p::p]=bytes((T-p*p)//p+1)
    k=1; xp=int((k*step).exp()-D('1e-24')); bucket={}
    for p in range(3,T+1,2):
        if not P[p]:continue
        while p>xp:
            k+=1;xp=int((k*step).exp()-D('1e-24'))
        bucket.setdefault(k,[]).append(p)
    result=[];tail=UNIT
    for k,ps in sorted(bucket.items(),reverse=True):
        n=len(ps);J=min(n,top//k+2)
        E=[UNIT]+[0]*J
        for count,p in enumerate(ps,1):
            tail=cd(tail*(p-1),p-2)
            for j in range(min(count,J),0,-1):
                E[j]+=cd(E[j-1],p-1)
        result.append((k,E,tail))
    return result[::-1]

@lru_cache(None)
def table(S,S1,a,step,outer_upper,one_sided=False):
    assert S*D('.093')>LN and a>=D('.093') and S1/S<=D('1.10')
    den=2 if outer_upper else 1
    top=up(D('.70')*S/step)
    assert top*step/S<1
    v=endpoint_guard(S,D('1e-9'))
    norm=(1+EPS)*a*S1/LN
    main=(1+v)*(1+2/S if outer_upper else 1)*norm/(2*den*a)
    ap_up=[]; ap_down=[]
    for B in range(top+1):
        x=D('.5')-B*step/S
        hard=min(x*S,x*S1)-D('1e-26')
        kap=D('.269')*gm_multiplier(-hard,S,S1,True)
        price=kap*S1**2/(D('.74')*den)*(-hard).exp()
        if one_sided:
            fraction=(-S/2-hard).exp()
            raw=min(D('.25')+D('.75')*fraction,
                    *(density+remainder*fraction for density,remainder in wheels()))
            up_cap=S1**2/(D('.74')*den)*raw
            down_cap=S1/(2*D('.74')*den)
            up_price,down_price=min(price,up_cap),min(price,down_cap)
        else:
            up_price=down_price=price
        ap_up.append(up(UNIT*(up_price+D('1e-25'))))
        ap_down.append(up(UNIT*(down_price+D('1e-25'))))
    modes=[]
    for med_upper in (False,True):
        states=[ap_up[:],ap_down[:]] if med_upper else [ap_down[:],ap_up[:]]
        for k,E,tail in blocks(step,top):
            n=len(E)-1
            W=[[0]*(top+1) for _ in range(2)]
            fail=up(main*tail+D('1e-20'))
            for parity in (0,1):
                parent=states[parity];out=W[parity]
                for B in range(top+1):
                    extra=0
                    for j in range(min(n,(top-B)//k+2),0,-1):
                        bn=B+j*k;pn=parity^(j%2)
                        checked=bool(pn)==med_upper
                        if checked and bn+k>top:
                            val=fail
                        elif bn<=top:
                            cont=states[pn][bn]+extra
                            val=min(fail,cont) if checked else cont
                        else:
                            val=0
                        extra=cd(E[j]*val,E[j-1])
                    out[B]=parent[B]+extra
            states=W
        modes.append(states[0])
    return modes

def quote(S,S1,a,step,outer_upper,B,medupper,one_sided=False):
    # Root has at most one unchecked first extension, with tag ceil(log(T)/step).
    modes=table(S,S1,a,step,outer_upper,one_sided)
    assert B+up(LN/step)+1<len(modes[0])
    return D(modes[int(medupper)][B])/UNIT+D('1e-23')

if __name__=='__main__':
    import sys
    S,S1,step=map(D,sys.argv[1:4])
    modes=table(S,S1,D('.093'),step,True)
    for b in (int(D(50)/step),int(D(90)/step),int(D(120)/step)):
        print(b,*[D(m[b])/UNIT for m in modes])
