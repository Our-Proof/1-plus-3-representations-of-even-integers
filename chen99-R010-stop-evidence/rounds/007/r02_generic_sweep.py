"""Count enough true candidates for the two ordinary gcd masks at five lower-sieve cutoffs."""
from math import prod
import r02_actual as m


def two_minima(ap):
    sizes=[q-1 for q in m.Q]
    table=[0]*prod(sizes)
    for p in ap:
        idx=0
        for q in m.Q:
            idx=idx*(q-1)+p%q-1
        table[idx]+=1
    for i in range(len(m.Q)):
        table=m.complement_axis(table,sizes,i)
    active=min(table)
    # For q=3 the marginal divisor is q-2=1.
    inactive=min(m.axis_sum(table,sizes,0))
    return active,inactive

if __name__=='__main__':
    ps=m.prime_list(m.SIEVE_LIMIT)
    H=4*10**18-40000
    for z in (3000,5000,10000,20000,30000):
        a=b=0
        for ap,pairs in m.lower_boxes(H,z,16,ps):
            c,d=two_minima(ap)
            a+=c*pairs
            b+=d*pairs
        print(z,a,b,flush=True)
