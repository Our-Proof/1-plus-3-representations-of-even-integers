"""Bound both ordinary supports and the old switching upper support by dyadic counting."""
from math import comb,isqrt
from itertools import groupby
from fractions import Fraction as F

T=1500000
def count(k, signs, height=32):
    # k is 16 times the traditional Rosser depth. This variant uses p^2 in its cutoff.
    power=T**(k*(height//16))
    J=((3**height*power-1)//25**height).bit_length()
    flags=bytearray(b'\1')*(T+1)
    for p in range(2,isqrt(T)+1):
        if flags[p]:flags[p*p::p]=bytes((T-p*p)//p+1)
    P=[p for p in range(3,T+1) if flags[p]]
    primeprod=ratio=1
    maxphi=F(1)
    for p in P:
        primeprod*=p
        if primeprod**height>=F(3,25)**height*power:break
        maxphi*=F(p,p-1)
    groups=[(b,tuple(ps)) for b,ps in groupby(P,key=lambda p:(p**height).bit_length()-1)]
    bits=160
    assert J+J//groups[0][0]<bits*height
    mask=(1<<(bits*J))-1
    outputs=[]
    for parity in signs:
        E,O=1,0
        for b,ps in reversed(groups):
            m=len(ps)
            allowed=((power-1)//ps[0]**(3*height)).bit_length()
            check=(1<<(min(J,allowed)*bits))-1
            e,o=E,O
            for j in range(1,min(m,(J-1)//b)+1):
                if parity==1:
                    e,o=(o<<(b*bits))&mask,((e&check)<<(b*bits))&mask
                else:
                    e,o=((o&check)<<(b*bits))&mask,(e<<(b*bits))&mask
                if not e and not o:break
                f=comb(m,j)
                E+=f*e;O+=f*o
        outputs.append((E+O)%((1<<bits)-1))
    ans=sum(outputs)
    assert ans*maxphi<=6*ans
    return outputs,maxphi
if __name__=='__main__':
    for k,signs in ((78,(1,)),(94,(0,1)),(72,(1,))):
        n,K=count(k,signs)
        print(k,n,'max d/phi',K,'S below',6*sum(n),flush=True)
