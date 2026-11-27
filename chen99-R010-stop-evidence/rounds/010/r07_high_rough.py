"""Apply the three-factor certificate to the high bands without changing weights."""
from bisect import bisect_left
from collections import defaultdict
from math import gcd
import sys
from r07_transition import R,W,B,K,M,CLASSES,UNIT,weights,ceildiv,divisors,prime_factors
from r07_rough_cap import parameters,Q,J

def run(lo,step):
    assert lo>R*R//17
    rows=weights()
    idx=[d for d,*_ in rows]
    config,recips,repeats=parameters(rows,lo*5//4)
    rates=[]
    for tab,mass,count in config:
        base_g,base_c=tab[1]
        excluded={}
        for d in idx:
            divs=divisors(prime_factors(d))
            g=sum(mu*tab[v][0] for v,mu,_ in divs if v in tab)
            c=sum(mu*tab[v][1] for v,mu,_ in divs if v in tab)
            excluded[d]=(base_g-g,c)
        rates.append((base_g,excluded,mass,count))
    costs=defaultdict(lambda:[0,0])
    for i,(d,ld,phd,ad,bd) in enumerate(rows):
        for j in range(bisect_left(idx,ceildiv(lo,d)),i):
            e,le,phe,ae,be=rows[j]
            if gcd(d,e)>1:continue
            h=d*e
            numerator=ceildiv(B*recips,h*Q)+repeats
            for base,exc,mass,count in rates:
                gd,cd=exc[d];ge,ce=exc[e]
                g=base-gd-ge
                c=min(cd,ce)
                assert g>0
                numerator+=ceildiv(CLASSES*B*UNIT*mass*g+15*W*h*Q*c*c*count,W*h*Q*g*g)
            cap=max(ceildiv(numerator,J),ceildiv(M,phd*phe))
            sign=1 if ld*le>0 else -1
            price=cap*((ad*ae+sign)//2)-max(0,cap*bd*be-M)
            if sign<0:price+=ceildiv(M,phd*phe)
            b=costs[h//step]
            b[0]+=1
            b[1]+=ceildiv(2*abs(ld*le)*price,K*K*h)
    print('h_from pairs paid')
    n=c=0
    for k,(j,v) in sorted(costs.items(),reverse=True):
        n+=j;c+=v
        print(max(lo,k*step),n,c)
if __name__=='__main__':
    run(*(map(int,sys.argv[1:] or ('179000000','1000000'))))
