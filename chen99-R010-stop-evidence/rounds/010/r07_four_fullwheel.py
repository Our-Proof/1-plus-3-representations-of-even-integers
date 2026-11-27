"""Four rough factors, with exact smallest-prime prefix maxima on the full 15015 wheel."""
from bisect import bisect_right
from fractions import Fraction as F
from math import gcd,isqrt,comb,prod
from operator import mul
from r07_unfiltered_triples import piupper
B=401*10**16;Z=5000;SIEVE=2_000_000

def primes(limit):
    a=bytearray(b'\1')*(limit//2+1);a[0]=0
    for p in range(3,isqrt(limit)+1,2):
        if a[p//2]:
            k=p*p//2;a[k::p]=b'\0'*((len(a)-1-k)//p+1)
    return [2]+[2*i+1 for i,v in enumerate(a) if v and 2*i+1<=limit]

def max_prefix(ps,lo,ends,qs):
    width=prod(p-1 for p in qs);v=[0]*width;idx=lo;caps={};axes=[];step=1
    for p in qs:
        axes.append({a:[step*(r-1) for r in range(1,p) if r!=a] for a in range(1,p)});step*=p-1
    for h in ends:
        while idx<len(ps) and ps[idx]<=h:
            a=ps[idx];inds=[0]
            for p,axis in zip(qs,axes):inds=[i+j for i in inds for j in axis[a%p]]
            assert len(inds)==prod(p-2 for p in qs)
            for i in inds:v[i]+=1
            idx+=1
        caps[h]=max(v)
    return caps

def run(d=64):
    ps=primes(SIEVE);lo=bisect_right(ps,Z);max_a=isqrt(isqrt(B-1))
    assert max_a<SIEVE and max_a**4<B<=(max_a+1)**4
    u=v=1;bins=[];edges=[];budget=[];old=lo
    while Z**4*u<B*v:
        budget.append(min(max_a,(B*v-1)//(Z**3*u)))
        u*=d+1;v*=d;stop=min((Z*u-1)//v,(B-1)//Z**3)
        edges.append(min(max_a,stop))
        cnt=bisect_right(ps,stop) if stop<=SIEVE else piupper(stop)
        total=max(old,cnt);bins.append(total-old);old=total
    s=sorted(set(edges)|set(budget));caps=max_prefix(ps,lo,s,(3,5,7,11,13));oldcaps=max_prefix(ps,lo,s,(3,5,7))
    assert all(caps[x]<=oldcaps[x] for x in s)
    print('bin denominator, levels, prefix endpoints, full/old maxima at max_a',d,len(bins),len(s),caps[max_a],oldcaps[max_a],flush=True)
    n=len(bins);answer=oldanswer=0
    # Same exact sorted virtual-rank product box logic as the prior four-factor proof.
    # In every box, a<=min(exact early b endpoint if <=max_a, X/(virtual lower bcd)).
    for i in range((n-1)//3+1):
        a=bins[i]
        if not a:continue
        vx=[caps[min(edges[i],b)] for b in budget];vy=[oldcaps[min(edges[i],b)] for b in budget]
        for j in range(i,(n-1-i)//2+1):
            b=bins[j]
            if not b:continue
            hi=n-i-j;key=i+2*j
            count=comb(a+2,3) if i==j else a*comb(b+1,2)
            answer+=count*vx[key];oldanswer+=count*vy[key]
            cc=comb(a+1,2) if i==j else a*b
            if j+1<hi:
                answer+=cc*sum(map(mul,bins[j+1:hi],vx[i+2*j+1:n]))
                oldanswer+=cc*sum(map(mul,bins[j+1:hi],vy[i+2*j+1:n]))
    assert answer<=oldanswer
    print('old wheel 105 upper with new directed pi',oldanswer,'full wheel 15015 upper',answer,'saving',oldanswer-answer,flush=True)
    print('replacement M',9687176184422097+answer+13515783,flush=True)
if __name__=='__main__':
    import sys
    run(int(sys.argv[1]) if len(sys.argv)>1 else 64)
