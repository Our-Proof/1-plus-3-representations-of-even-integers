"""Inclusion-exclusion audit, independent of the iterative Chinese remainder sieve."""
from math import prod
from lead_crt_gap import SMALL,H,U

OFFSETS=(343,539,637,833,847,931,1001,1127,1183,1309,1331,1421,1463,1519,1547,1573,1729,1771,1813)


def coefficients(q,forbid_zero):
    n=1<<len(OFFSETS)
    out=bytearray(n)
    out[0]=q-forbid_zero
    peers=[sum(1<<j for j,x in enumerate(OFFSETS) if x%q==d%q) for d in OFFSETS]
    for s in range(1,n):
        bit=s&-s
        j=bit.bit_length()-1
        t=s^bit
        distinct=not(t&peers[j]) and not(forbid_zero and OFFSETS[j]%q==0)
        out[s]=out[t]-distinct
    return out


def verify():
    tabs=[coefficients(q,q==7) for q in SMALL]
    signs=tuple(1 if mask.bit_count()%2==0 else -1 for mask in range(1<<len(OFFSETS)))
    for cutoff,expected in ((10,30300),(11,6733046),(12,920618316),(13,106280844746)):
        actual=sum(sign*prod(t) for sign,t in zip(signs,zip(*tabs[:cutoff])))
        assert actual==expected
        period=30*prod(SMALL[:cutoff])
        print(cutoff,period,actual,(U-H)//period*actual)


if __name__=='__main__':verify()
