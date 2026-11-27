"""Upper and lower medium Rosser support cardinalities by outward floor labels."""
from math import isqrt,comb
from functools import lru_cache
from decimal import Decimal as D
T=1500000
scale=8;lane=192
P=bytearray([1])*(T+1)
for p in range(2,isqrt(T)+1):
    if P[p]:P[p*p::p]=bytes((T-p*p)//p+1)
@lru_cache(None)
def prime_blocks(scale,first):
    blocks={}
    for p in range(first,T+1,2):
        if P[p]:
            b=(p**scale).bit_length()-1
            blocks[b]=blocks.get(b,0)+1
    return blocks

def bound(k,check_parity,scale=8,first=3):
    assert scale in (8,16,32)
    blocks=prime_blocks(scale,first)
    num,den={3:(3,25),5:(5,49),7:(11,169)}[first]
    # floor(log2(x))+1 is unchanged on replacing positive x by floor(x).
    power=T**(k*scale//8)
    check=isqrt(power).bit_length()
    limit=isqrt((num**(2*scale))*power//(den**(2*scale))).bit_length()
    assert limit+(limit-1)//min(blocks)<scale*(lane-1)
    total_mask=(1<<(lane*limit))-1
    states=[1,0]
    for b,num in sorted(blocks.items(),reverse=True):
        acc=states[:]
        for j in range(1,min(num,(limit-1)//b)+1):
            C=comb(num,j)
            for parity in (0,1):
                final=(parity+j)%2
                last=j if final==check_parity else j-1
                cut=limit-j*b
                if last:cut=min(cut,check-(last+2)*b)
                if cut<=0:continue
                src=states[parity]&((1<<(lane*cut))-1)
                acc[final]+=(src*C)<<(lane*j*b)
        states=[v&total_mask for v in acc]
    return sum(states)%((1<<lane)-1)
if __name__=='__main__':
    from argparse import ArgumentParser
    p=ArgumentParser()
    p.add_argument('levels',nargs='*',type=int,default=[32,40,48,56,64,72,78,84,88,94,106])
    p.add_argument('--scale',type=int,choices=[8,16,32],default=8)
    p.add_argument('--first',type=int,choices=[3,5,7],default=3)
    args=p.parse_args()
    for k in args.levels:
        print(k,bound(k,1,args.scale,args.first),bound(k,0,args.scale,args.first),flush=True)
