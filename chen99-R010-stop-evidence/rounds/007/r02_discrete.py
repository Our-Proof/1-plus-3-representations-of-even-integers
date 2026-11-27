"""Integer pigeonhole obstruction after retaining the true classes at W=15015."""
from r02_generic_sweep import m, two_minima
from math import isqrt


def keep(n,ps):
    for q in ps:
        if q-1>n:
            break
        n-=n//(q-1)
    return n


if __name__=='__main__':
    ps=m.prime_list(m.SIEVE_LIMIT); extra=[p for p in ps if p>13]
    H=4*10**18-40000; r=1414213573
    for z in (3000,5000,10000,20000,30000):
        total=0
        for ap,pairs in m.lower_boxes(H,z,32,ps):
            core,_=two_minima(ap)
            total+=pairs*keep(core,extra)
        loss=isqrt(H//r)*(H//(z*r))
        print(z,total-loss,loss,flush=True)
