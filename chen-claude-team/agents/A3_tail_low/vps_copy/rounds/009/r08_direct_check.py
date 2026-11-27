"""Tiny exact-prime model for the weighted box program, including repeated factors."""
from bisect import bisect_right
from math import gcd,isqrt,prod,log
from pathlib import Path
import sys,json
from r08_scale_direct import config
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'003'))
from r08_grid import prime_list

def model():
    z=101;N=210*476191;T=8
    cfg=config(N,N+1,z,T,8,2)
    lo,hi=cfg['ce'][0],cfg['ce'][-1]
    primes=prime_list(hi)
    cfg['ce']=list(range(lo,hi+1))
    cfg['cl']=cfg['cu']=[bisect_right(primes,c) for c in cfg['ce']]
    ps=[p for p in primes if p>z]
    mod=prod(q for q in (11,13,17,19) if N%q)
    mass=0.0
    for i,a in enumerate(ps):
        if a**3>N:break
        for j in range(i,len(ps)):
            b=ps[j]
            if a*b*b>N:break
            for k in range(j,len(ps)):
                c=ps[k];m=a*b*c;p=N-m
                if p<2:break
                if gcd(p,mod)>1:continue
                g=min(1,(T+2)*(m-2)/(2*(N-2)))
                mass+=g*log(p)/(int(100*log(N+1)+1)/100)
    return cfg,N,mass
if __name__=='__main__':
    cfg,N,mass=model()
    if '--layer' in sys.argv:
        from r08_layers import config as layer_config
        z=101
        inp=layer_config(N,N+1,z,8,8,12,64)
        ps=prime_list(inp['e'][-1])
        inp['pi']=[bisect_right(ps,x) for x in inp['e']]
        inp['right']=inp['e']
        inp['g']=[[lo,hi,bisect_right(ps,hi)-bisect_right(ps,lo),bisect_right(ps,lo)] for lo,hi,n,k in inp['g']]
        print(json.dumps(inp,separators=(',',':')))
    elif '--input' in sys.argv:print(json.dumps(cfg,separators=(',',':')))
    else:print(N,mass)
