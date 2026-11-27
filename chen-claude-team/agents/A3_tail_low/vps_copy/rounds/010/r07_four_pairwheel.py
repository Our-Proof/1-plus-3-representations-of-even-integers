"""Four-prime upper bound: full wheel, and two true shortest-role primitive character energies."""
from fractions import Fraction as F
from math import isqrt,comb,prod
from bisect import bisect_right
from operator import mul
from r07_four_fullwheel import B,Z,SIEVE,primes,max_prefix,piupper
P=(3,5,7,11,13);M0=32;W=prod(P);PH=prod(p-1 for p in P);MASS=prod(p-2 for p in P)
mods=[prod(P[i] for i in range(5) if m>>i&1) for m in range(M0)]
ph=[prod(P[i]-1 for i in range(5) if m>>i&1) for m in range(M0)]
fac=[prod(P[i]-2 for i in range(5) if not m>>i&1) for m in range(M0)]
def roots(sq):
    e=[s*f for s,f in zip(sq,ph)]
    for i in range(5):
        for m in range(1,M0):
            if m>>i&1:e[m]-=e[m^(1<<i)]
    assert min(e)>=0
    return tuple(isqrt(v-1)+1 if v else 0 for v in e)
def add(h,sq,p):
    for k,d in enumerate(mods):
        x=p%d;v=h[k].get(x,0);sq[k]+=2*v+1;h[k][x]=v+1

def run(d=64):
    ps=primes(SIEVE);lo=bisect_right(ps,Z);ma=isqrt(isqrt(B-1));u=v=1;bins=[];edges=[];bud=[];end=[];old=lo
    while Z**4*u<B*v:
        bud.append(min(ma,(B*v-1)//(Z**3*u)))
        u*=d+1;v*=d;stop=min((Z*u-1)//v,(B-1)//Z**3);end.append(stop);edges.append(min(ma,stop))
        count=bisect_right(ps,stop) if stop<=SIEVE else piupper(stop)
        total=max(old,count);bins.append(total-old);old=total
    s=sorted(set(edges)|set(bud));caps=max_prefix(ps,lo,s,P)
    ar={};h=[{} for _ in mods];sq=[0]*M0;idx=lo
    for x in s:
        while ps[idx]<=x:add(h,sq,ps[idx]);idx+=1
        ar[x]=(idx-lo,roots(sq))
    br={};idx=lo
    for i,x in enumerate(end):
        if i>(len(bins)-1)//3 or x>SIEVE:break
        h=[{} for _ in mods];sq=[0]*M0;k=idx
        while idx<len(ps) and ps[idx]<=x:add(h,sq,ps[idx]);idx+=1
        assert idx-k==bins[i]
        br[i]=(idx-k,roots(sq))
    print('true b bins',len(br),'of',len(bins),'a prefix endpoints',len(s),flush=True)
    answer=orig=0;n=len(bins);improved=0
    for i in range((n-1)//3+1):
        a=bins[i]
        if not a:continue
        va=[caps[min(edges[i],b)] for b in bud]
        vx=[a*c for c in va]
        if i in br:
            bb,rb=br[i];assert bb==a
            dc={}
            for x in set(min(edges[i],v) for v in bud):
                aa,ra=ar[x];num=MASS*aa*bb+sum(fac[k]*ra[k]*rb[k] for k in range(1,M0));dc[x]=min(bb*caps[x],num//PH)
            vx=[dc[min(edges[i],b)] for b in bud]
            improved+=sum(x<y for x,y in zip(vx,[a*c for c in va]))
        for j in range(i,(n-1-i)//2+1):
            b=bins[j]
            if not b:continue
            key=i+2*j;hi=n-i-j
            cnt=comb(a+2,3) if i==j else a*comb(b+1,2)
            orig+=cnt*va[key]
            if i==j:answer+=cnt*va[key]
            else:answer+=comb(b+1,2)*vx[key]
            cc=comb(a+1,2) if i==j else a*b
            if j+1<hi:
                base=sum(map(mul,bins[j+1:hi],va[key+1:n]));orig+=cc*base
                answer+=cc*base if i==j else b*sum(map(mul,bins[j+1:hi],vx[key+1:n]))
    print('improved pair cap occurrences',improved,'base fullwheel',orig,'two-real-role fullwheel',answer,'saving',orig-answer,flush=True)
    print('M',9687176184422097+answer+13515783,flush=True)
    assert answer<=orig
if __name__=='__main__':run()
