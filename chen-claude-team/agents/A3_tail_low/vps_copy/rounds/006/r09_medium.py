"""Parity-directed finite presieve with support H and checked extension d*p < H."""
from argparse import ArgumentParser
from itertools import groupby
from math import isqrt

U=1<<58
LANE=192
RADIX=1<<LANE

def ceil_ratio(a,b):
    return -(-a//b)

def prime_groups(T,scale,K):
    flags=bytearray(b'\1')*(T+1)
    for q in range(2,isqrt(T)+1):
        if flags[q]:
            flags[q*q::q]=bytes((T-q*q)//q+1)
    def labelled():
        previous=1
        for p in range(3,T+1):
            if not flags[p]:continue
            b=(p**scale).bit_length()-1
            old=(previous**scale).bit_length()-1
            yield (b,old,previous!=1),p
            previous=p
    blocks=[]
    for key,entries in groupby(labelled(),key=lambda pair:pair[0]):
        D,C=[U]+[0]*K,[0]*(K+1)
        for _,p in entries:
            for j in range(K,-1,-1):
                D[j]+=ceil_ratio(D[j]+(D[j-1] if j else 0),p-2)
                C[j]+=ceil_ratio(C[j]+(C[j-1] if j else U),p-2)
        blocks.append((*key,D,C))
    return blocks

def prove(J,K,blocks,tested):
    mask=(1<<(LANE*J))-1
    ones=mask//(RADIX-1)
    state=[U,0]
    loss=0
    for b,old,old_not_one,D,C in reversed(blocks):
        upper_pair=b+1+old+int(old_not_one)
        cut=max(0,J-b-old)
        # For k preceding primes, their true logarithmic label sum < label+k.
        # Additionally k<=floor(label/b), since their labels are at least b.
        fail=max(0,J-upper_pair-K)
        while fail<J and fail+min(K,fail//b)+upper_pair<J:
            fail+=1
        retain=(1<<(LANE*cut))-1
        cur=state
        new=[0,0]
        penalty=0
        assert max(D+C).bit_length()<75
        for j in range(K+1):
            new[0]+=D[j]*cur[0]
            new[1]+=D[j]*cur[1]
            extracted=cur[1-tested]>>(LANE*fail)
            penalty+=C[j]*(extracted%(RADIX-1))
            nxt=[cur[1],cur[0]]
            nxt[tested]&=retain
            cur=[(v<<(LANE*b))&mask for v in nxt]
            if not any(cur):break
        loss+=ceil_ratio(penalty,U)
        up=ones*(U-1)
        assert J*2**100 < RADIX-1 and (K+1)*2**175 < RADIX
        assert all(not ((v+up)&~(ones*((1<<158)-1))) for v in new)
        state=[((v+up)>>58)&(ones*((1<<100)-1)) for v in new]
    return loss

def main(T,ks,scale):
    small=[n for n in range(3,1000,2) if all(n%d for d in range(2,isqrt(n)+1))]
    params=[]
    for k in ks:
        H16=T**k
        product=1
        K=0
        for p in small:
            product*=p
            if product**16>=H16:break
            K+=1
        # K bounds accepted prefix length. A failed prefix may be one longer.
        assert H16&(H16-1)
        J=((H16**scale).bit_length()-1)//16+1
        params.append((k,J,K))
    groups=prime_groups(T,scale,max(K for _,_,K in params))
    for k,J,K in params:
        print(T,k,scale,J,K,*[prove(J,K,groups,v) for v in (1,0)],'/',U,flush=True)
if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('T',type=int)
    p.add_argument('ks',nargs='+',type=int)
    p.add_argument('--scale',type=int,default=16)
    args=p.parse_args()
    main(args.T,args.ks,args.scale)
