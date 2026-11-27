"""Independent real-bin check of the primitive multiplicative-character moment inequality."""
from array import array
from math import prod,isqrt
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'004'))
from r08_p2_fine import prime_list
def root(v):
    r=isqrt(v);return r+(r*r<v)
def sample(h):
    N=2*1414213573**2;qs=[3,5,7,11,13,h]
    mods=[prod(q for i,q in enumerate(qs) if m&(1<<i)) for m in range(64)]
    phi=[prod(q-1 for i,q in enumerate(qs) if m&(1<<i)) for m in range(64)]
    factor=[prod(q-2 for i,q in enumerate(qs[:-1]) if not(m&(1<<i))) for m in range(64)]
    ps=prime_list(10**6)
    a=[p for p in ps if 5000<p<=500000];b=[p for p in ps if 900000<p<=1000000]
    def moments(v):
        hist=[];e=[]
        for d,f in zip(mods,phi):
            data=array('I',[0])*d; hist.append(data)
            for p in v:data[p%d]+=1
            e.append(f*sum(x*x for x in data))
        for i in range(6):
            for m in range(64):
                if m&(1<<i):e[m]-=e[m^(1<<i)]
        assert min(e)>=0
        return hist,e
    hist,ea=moments(a);_,eb=moments(b)
    numer=factor[0]*len(a)*len(b)-sum(factor[m]*root(ea[m])*root(eb[m]) for m in range(1,64))
    lower=max(0,-(-numer//phi[-1]));true=0
    for p in b:
        for m in range(32,64):
            q=mods[m];t=(N*pow(p,-1,q))%q
            true+=(-1)**((m^32).bit_count())*hist[m][t]
    assert 0<lower<=true
    print(h,len(a),len(b),lower,true,ea[-1],eb[-1])
if __name__=='__main__':
    for h in (17,19):sample(h)
