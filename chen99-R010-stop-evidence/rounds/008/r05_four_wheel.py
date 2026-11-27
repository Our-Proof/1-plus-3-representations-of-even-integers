"""Four rough factors with the actual smallest factor sieved modulo 105."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from math import gcd,isqrt,comb
from r05_average import B,CUT,prime_list,SIEVE_LIMIT,dusart_upper


def calculate(d,z=CUT):
    W=105; ps=prime_list(SIEVE_LIMIT)
    lo=bisect_right(ps,z)
    max_a=isqrt(isqrt(B-1))
    assert max_a**4<B<=(max_a+1)**4
    u=v=1;bins=[];edges=[];budget=[];old=lo
    while z**4*u<B*v:
        budget.append(min(max_a,(B*v-1)//(z**3*u)))
        u*=d+1;v*=d
        stop=min((z*u-1)//v,(B-1)//z**3)
        edges.append(min(max_a,stop))
        total=max(old,dusart_upper(stop,ps));bins.append(total-old);old=total
    s=sorted(set(edges)|set(budget))
    # The smaller factor a is a true prime <= B^(1/4). Its unit residues
    # cannot be zero or the prescribed unit N/(bcd) modulo 3,5,7.
    ts=[t for t in range(W) if gcd(W,t)==1]
    allowed={r:[i for i,t in enumerate(ts) if gcd(r-t,W)==1] for r in ts}
    totals=[0]*len(ts);idx=lo;cap={}
    for x in s:
        while ps[idx]<=x:
            for i in allowed[ps[idx]%W]:totals[i]+=1
            idx+=1
        cap[x]=max(totals)
    n=len(bins);answer=0
    for i in range((n-1)//3+1):
        a=bins[i]
        if not a:continue
        caps=[cap[min(edges[i],b)] for b in budget]
        for j in range(i,(n-1-i)//2+1):
            b=bins[j]
            if not b:continue
            hi=n-i-j
            count=comb(a+2,3) if i==j else a*comb(b+1,2)
            answer+=count*caps[i+2*j]
            c=comb(a+1,2) if i==j else a*b
            answer+=c*sum(bins[k]*caps[i+j+k] for k in range(j+1,hi))
    print('bin denominator, cost levels, four-prime upper',d,n,answer)
    return answer

if __name__=='__main__':
    import sys
    calculate(int(sys.argv[1]) if len(sys.argv)>1 else 32,int(sys.argv[2]) if len(sys.argv)>2 else CUT)
