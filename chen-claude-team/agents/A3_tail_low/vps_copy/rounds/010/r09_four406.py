"""Count a superset of the true ordered four-prime products in the 4.06 window."""
from math import isqrt,comb
from decimal import Decimal as Z,getcontext
z=40000
A=402*10**16
B=406*10**16
T=1024
def main():
    maximum=(B-1)//z**3
    sieve=bytearray([1])*(maximum+1)
    sieve[:2]=bytes(2)
    for p in range(2,isqrt(maximum)+1):
        if sieve[p]:sieve[p*p::p]=bytes((maximum-p*p)//p+1)
    # Bin j starts at z*(1025/1024)^j, inclusive.
    hi,lo=1,1
    bins=[]
    start=z
    while z**4*hi<B*lo:
        hi*=T+1
        lo*=T
        stop=min(maximum,(z*hi-1)//lo)
        bins.append(sum(sieve[start:stop+1]))
        start=stop+1
    cap=len(bins)-1
    counts=[[0]*(cap+1) for _ in range(5)]
    counts[0][0]=1
    for j,a in enumerate(bins):
        if not a:continue
        for k in reversed(range(4)):
            for copies in range(1,5-k):
                delta=copies*j
                if delta>cap:break
                mult=comb(a+copies-1,copies)
                for s in range(cap-delta+1):
                    counts[k+copies][s+delta]+=counts[k][s]*mult
    total=sum(counts[4])
    assert total<=23895855160 and B<z**5
    getcontext().prec=60
    assert Z('42.83')<Z(402*10**16).ln().next_minus()<Z(402*10**16).ln().next_plus()<Z('42.84')
    assert Z('42.84')<Z(B).ln().next_minus()<Z(B).ln().next_plus()<Z('42.85')
    print('four-factor cap',total,'published charge',23895855160,'bins',len(bins))
    print('first/last 210 multiples',((A+209)//210)*210,(B//210)*210,'number',B//210-(A-1)//210)
if __name__=='__main__':main()
