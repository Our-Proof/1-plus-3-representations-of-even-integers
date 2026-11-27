"""Exact polynomial suffix convolution for fine four-factor virtual-rank boxes."""
from bisect import bisect_right
from math import isqrt,comb
from operator import mul
from r07_four_fullwheel import B,Z,SIEVE,primes,max_prefix,piupper
from r02_buthe_endpoints import pi_new

def run(d=256,buthe=True):
    ps=primes(SIEVE);lo=bisect_right(ps,Z);ma=isqrt(isqrt(B-1));u=v=1;bins=[];edges=[];bud=[];old=lo
    while Z**4*u<B*v:
        bud.append(min(ma,(B*v-1)//(Z**3*u)))
        u*=d+1;v*=d;x=min((Z*u-1)//v,(B-1)//Z**3);edges.append(min(ma,x))
        val=bisect_right(ps,x) if x<=SIEVE else (pi_new(x)[1] if buthe else piupper(x))
        total=max(old,val);bins.append(total-old);old=total
    s=sorted(set(edges)|set(bud));caps=max_prefix(ps,lo,s,(3,5,7,11,13));n=len(bins)
    width=((sum(bins)**2+sum(bins)).bit_length()+7)//8;bits=8*width
    code=int.from_bytes(b''.join(a.to_bytes(width,'little') for a in bins),'little')
    print('fine levels, prefix endpoints, base byte width, buthe',n,len(s),width,buthe,flush=True)
    answer=0
    for i in range((n-1)//3+1):
        a=bins[i];code-=a<<(bits*i)
        if not a:continue
        va=[caps[min(edges[i],b)] for b in bud]
        # b,c,d all in bin i; then exactly two in i and the third larger.
        answer+=comb(a+2,3)*va[3*i]
        answer+=comb(a+1,2)*sum(map(mul,bins[i+1:n-2*i],va[3*i+1:n]))
        # Exactly one smallest virtual bin i. The larger two form an unordered multiset.
        kmax=n-3*i-3
        if kmax<0:continue
        suffix=code>>(bits*(i+1));sq=suffix*suffix
        bytes0=(sq&((1<<(bits*(kmax+1)))-1)).to_bytes(width*(kmax+1),'little')
        subtotal=0
        for s0 in range(kmax+1):
            coeff=int.from_bytes(bytes0[s0*width:(s0+1)*width],'little')
            if s0%2==0:coeff+=bins[i+1+s0//2]
            assert coeff%2==0
            subtotal+=(coeff//2)*va[3*i+2+s0]
        answer+=a*subtotal
    print('four-factor upper',answer,'M with latest triple/five',9674468736636557+answer+13515783,flush=True)
    if d==64 and not buthe:assert answer==339580337735059
    return answer
if __name__=='__main__':
    import sys
    run(int(sys.argv[1]) if len(sys.argv)>1 else 256,'--dusart' not in sys.argv)
