"""Finite medium-block Rosser certificate at supplied levels u=k/16."""
from argparse import ArgumentParser
from pathlib import Path
from math import isqrt
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'003'))
from r04_weights import gap,unit,ceil_div,scale

def compute(T,levels,first):
    sieve=bytearray([1])*(T+1)
    for p in range(2,isqrt(T)+1):
        if sieve[p]: sieve[p*p::p]=bytes((T-p*p)//p+1)
    params={}
    for k in levels:
        cutoff=T**k
        J=((T**(k*scale)).bit_length()-1)//16+1
        assert (cutoff**scale).bit_count()!=1
        product=1
        K=0
        for p in range(first,T+1):
            if sieve[p]:
                product*=p
                if product**16>=cutoff: break
                K+=1
        params[k]=(J,K)
    deg=max(K for J,K in params.values())
    assert deg<40
    blocks=[]
    for p in range(first,T+1):
        if not sieve[p]: continue
        b=(p**scale).bit_length()-1
        if not blocks or b!=blocks[-1][0]:
            D,C=[unit]+[0]*deg,[0]*(deg+1)
            blocks.append((b,D,C))
        div=p-2
        for j in range(deg,-1,-1):
            D[j]+=ceil_div(D[j]+(D[j-1] if j else 0),div)
            C[j]+=ceil_div(C[j]+(C[j-1] if j else unit),div)
    for k,(J,K) in params.items():
        assert J*(1<<100)<(1<<192)-1
        print(T,first,k,J,K,flush=True,end=' ')
        for par in (1,0):
            print(gap(J,K,blocks,par),end=' ',flush=True)
        print('/',unit,flush=True)
if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('T',type=int)
    parser.add_argument('levels',nargs='+',type=int)
    parser.add_argument('--first',choices=(3,5,7),type=int,default=7)
    args=parser.parse_args()
    compute(args.T,args.levels,args.first)
