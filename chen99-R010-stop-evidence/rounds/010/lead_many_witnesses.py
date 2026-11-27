"""Short windows containing targets with at least 100 or 256 distinct prime summands."""
from fractions import Fraction as F
from math import isqrt
from lead_local_fraction import C, c, ratio, high, f

def anchor_moments(u):
    spf=list(range(u+1))
    for p in range(2,isqrt(u)+1):
        if spf[p]==p:
            for n in range(p*p,u+1,p):
                if spf[n]==n:spf[n]=p
    bits=bytearray(u//8+1)
    for n in range(3,u+1,2):
        co=n//spf[n]
        if co==1 or spf[co]==co:bits[n//8]|=1<<(n%8)
    flags=int.from_bytes(bits,'little')
    s=flags.bit_count()
    total=pairs=0
    for gap in range(2,u,2):
        count=(flags&(flags>>gap)).bit_count()
        d=gap//(gap&-gap)
        num=den=1
        while d>1:
            p=spf[d];num*=p-1;den*=p-2
            while d%p==0:d//=p
        pairs+=count
        total+=count*((10**8*num+den-1)//den)
    assert pairs==s*(s-1)//2
    return s,F(total,10**8)


if __name__=='__main__':
    s,T=anchor_moments(99989)
    assert s==27834 and T==F(3868947107707333,6250000)
    assert F(24334,10**6)*(2+F(1,42**3))+F(99989,10**12)<1-c
    sources=c*s/F('100.7')
    population=F(1,2)+F(1,10**12)
    single=1/(population*(1/sources+16*C*T/s**2*ratio(42,5)/c**2))
    # For L>=100, s>=f*exp(L/2)/L.  L(L+.7)exp(-L/2) decreases.
    sources_high=c*f*10**21/F(10070)
    for k,claimed in [(100,F(1,24)),(256,F(1,60))]:
        local=single*(1-(k-1)*population/sources)**2
        far=high*(1-(k-1)*population/sources_high)**2
        assert (k-1)*population < min(sources,sources_high)
        assert min(local,far)>claimed
        print('representations, certified fraction, lower trillionths, upper-range lower trillionths',
              k,claimed,int(local*10**12),int(far*10**12))
