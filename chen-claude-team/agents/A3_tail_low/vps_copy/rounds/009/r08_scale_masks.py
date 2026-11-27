"""Certify the bad triple cap for any set of target-dividing auxiliary primes.

The JSON comes from the pair-residue grid in polynomial mode 2.
A sieve subset is chosen in each rectangle for the empty target mask.
Deleting forbidden tests whose q divides the target gives its Bonferroni cap.
"""
from itertools import combinations
from pathlib import Path
import sys,json

def load(data):
    Q=data['qs']
    S=list(map(int,data['single']))
    P=[[int(x) for x in row] for row in data['pair']]
    gross=int(data['gross']);empty=int(data['empty'])
    assert empty==gross-sum(S)+sum(map(sum,P))
    return Q,S,P,empty

def cap(poly,F):
    Q,S,P,empty=poly
    F=set(F);indices={j for j,q in enumerate(Q) if q in F}
    singles=sum(S[j] for j in indices)
    intersections=sum(x for i,row in enumerate(P) for j,x in enumerate(row) if i in indices or j in indices)
    return empty+singles-intersections

def bins(poly,A,B):
    Q=poly[0];S=poly[1];P=poly[2];empty=poly[3]
    result={};count=0
    growth=[S[j]-sum(P[max(j,k)][min(j,k)] for k in range(len(Q)) if k!=j) for j in range(len(Q))]
    def go(i,d,F,v):
        nonlocal count
        if B//d==(A-1)//d:return
        count+=1
        key=(Q[F[0]] if F else 0,Q[F[1]] if len(F)>1 else 0)
        result[key]=max(result.get(key,0),v)
        for j in range(i,len(Q)):
            if d*Q[j]>B:break
            change=growth[j]+sum(P[j][k] for k in F)
            go(j+1,d*Q[j],F+(j,),v+change)
    go(0,210,(),empty)
    return count,result

if __name__=='__main__':
    poly=load(json.loads(Path(sys.argv[1]).read_text()))
    if len(sys.argv)>2:print(cap(poly,map(int,sys.argv[2:])))
    else:print(poly[-1])
