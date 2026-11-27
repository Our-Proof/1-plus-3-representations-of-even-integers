"""Smallest uniform complementary-prime radii for genuinely local windows."""
from array import array
from math import isqrt
from r05_rescue import W,Q,assign,group_rows,small_primes

LIMIT=12000000
def run():
    # Straight Eratosthenes over the odds. This is independent of the segmented prime table.
    prime=bytearray([1])*((LIMIT+1)//2);prime[0]=0
    for p in small_primes(isqrt(LIMIT))[1:]:
        j=p*p//2;prime[j::p]=bytes((len(prime)-1-j)//p+1)
    bounds=array('I',[LIMIT+1])*Q
    for j,ok in enumerate(prime):
        if ok:
            n=2*j+1;r=n%Q
            if n<bounds[r]:bounds[r]=n
    groups=group_rows(assign())
    edge=[0]*260
    for rows in groups.values():
        v=sorted(bounds[c] for _,_,c in rows)
        edge=[max(x,y) for x,y in zip(edge,v)]
    print('chosen uniform ranks, complementary-prime upper radius')
    for k in (1,2,3,5,10,20,30,40,50,60,80,100):
        if edge[k-1]<=LIMIT:print(k,edge[k-1])
    G=1132*101
    for h in (1000000,2000000,5000000,10000000,10**8,10**9,10**12):
        ans=max((k*max(0,(h-d)//G),k,d) for k,d in enumerate(edge,1) if d<=LIMIT)
        print('length, guaranteed hits from low-rank rows, rank/radius',h,*ans)
    print('shortest width with a one-test hit by this construction',edge[0]+G)
if __name__=='__main__':run()
