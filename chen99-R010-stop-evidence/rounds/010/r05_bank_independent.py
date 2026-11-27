"""Independent fixed-x bank audit, original integer root and prime-power groups.
No large prime enumeration; trial division for tiny selected r only.
"""
from math import isqrt,prod
from functools import cache
from fractions import Fraction as F
from itertools import combinations
X=100_000_000_000; LEVEL=100_000;Y=1<<17;CAP=118097**4
S=(3,5,7,11,13,17,19,23,29)
E=(2072*(isqrt(X)+1)+999)//1000
# Only valid when factors of d are the chosen charge prime and earlier root primes.
@cache
def leaf(d,phi):
    if d<=LEVEL:return max(0,X//phi-E),-(-X//phi)+E
    u=26*((X+d-1)//d);b=(X//d).bit_length()-1
    if b>=1:u=min(u,(52000*X+693*b*phi-1)//(693*b*phi))
    return 0,u

@cache
def walk(d,phi,ps):
    if d>LEVEL or not ps:return leaf(d,phi)
    # Explicit interval subtraction using simultaneous CRT classes.
    last=ps[-1];a,b=walk(d,phi,ps[:-1]);c,e=walk(d*last,phi*(last-1),ps[:-1]);return max(0,a-e),b-c

th=64*5*17-(CAP**64).bit_length();L,U=walk(1,1,S);root=L-26*Y
print('X,cap,Y',X,CAP,Y,'error',E,'threshold',th,'raw wheel lo hi',L,U,'root',root)
for r in (31,149,997,65537):
    assert all(r%d for d in range(2,isqrt(r)+1))
    rate=min(th,64*17-(r**64).bit_length()+1);total=repeat=0;a=0;d=1
    while d<=CAP//r:
        a+=1;d*=r;phi=d-d//r
        lo,hi=walk(d,phi,S);total+=rate*hi
        repeat+=(a>=2)*rate*hi
        print('r,a,d,phi,lo,hi,rate,term',r,a,d,phi,lo,hi,rate,rate*hi)
    print('GROUP',r,total,repeat)
# Compare independent outputs to lead code only after they are constructed.
from lead_weighted_prime_bank import sift,raw,SMALL
assert S==SMALL and (L,U)==sift(1,1,len(S))
for r in (31,149,997,65537):
    d=r
    while d<=CAP:
        phi=d-d//r;assert walk(d,phi,S)==sift(d,phi,len(S));d*=r
print('independent root and all four groups match exact integers')
