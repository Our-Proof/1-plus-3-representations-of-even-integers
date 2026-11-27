"""Apply the weighted polynomial with 7 included in the possible forbidden primes."""
from pathlib import Path
from itertools import combinations
import sys,json
R=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(R/'009'))
from r08_scale_masks import load
A,B=401*10**16,402*10**16
FOUR=21416854202
def main(forced,forbidden,emit=None,positive_dump=None,quiet=False):
    def read(p):return json.loads((Path(__file__).parent/p).read_text())
    Q,S,P,empty=load(read('r08-layer30.json'))
    all_lower={tuple(map(int,k.split(','))):int(v) for k,v in read('r08-lower30.json').items()}
    for name in ('r08-lower30-add.json','r08-lower30-17.json','r08-lower30-last.json','r09-lower30-pairs.json','r08-lower30-complement.json'):
        if (Path(__file__).parent/name).exists():
            all_lower.update({tuple(map(int,k.split(','))):int(v) for k,v in read(name).items()})
    forced=set(forced);forbidden=set(forbidden)
    assert not forced&forbidden
    f_index=[i for i,q in enumerate(Q) if q in forced]
    if len(f_index)!=len(forced):raise ValueError('forced divisor outside polynomial')
    C=sum(1<<i for i in f_index)
    L=[(sum(1<<Q.index(q) for q in key),v) for key,v in all_lower.items()]
    given=30
    for k in f_index:given*=Q[k]
    U=empty+sum(S[k] for k in f_index)-sum(P[j][k] for j in range(len(Q)) for k in range(j) if j in f_index or k in f_index)
    grow=[S[j]-sum(P[max(i,j)][min(i,j)] for i in range(len(Q)) if j!=i) for j in range(len(Q))]
    total=weak=hits=0;worst=None;positive=None;first=None;cand=[];need=set();prototype={};gsizes={}
    def rec(i,d,F,msk,u):
        nonlocal total,weak,hits,worst,positive,first
        count=B//d-(A-1)//d
        if not count:return
        total+=1
        lb=max([0]+[v for mask,v in L if mask&msk==mask])
        net=lb-(u+999999)//1000000-FOUR
        seq=tuple(sorted(Q[j] for j in F))
        proto=tuple(q for q in seq if q not in forced)[:1]
        prototype[proto]=min(prototype.get(proto,net),net)
        gsizes[proto]=gsizes.get(proto,0)+1
        if worst is None or net<worst[0]:worst=(net,seq)
        if 0<net and (positive is None or net<positive[0]):positive=(net,seq)
        if emit is not None and net<=0:emit.append((d,F,net))
        if positive_dump is not None and net>0:positive_dump.write(str(msk)+'\t'+str(net)+'\n')
        if net<=0:
            weak+=1;hits+=count
            minimum=((A-1)//d+1)*d
            if first is None or minimum<first[0]:first=(minimum,seq)
            cand.append((count,seq,-net))
            if count<300:need.update(range(minimum,B+1,d))
        for k in range(i,len(Q)):
            if Q[k] in forced or Q[k] in forbidden:continue
            if d*Q[k]>B:break
            add=grow[k]+sum(P[max(k,j)][min(k,j)] for j in F)
            rec(k+1,d*Q[k],F+(k,),msk|1<<k,u+add)
    rec(0,given,tuple(f_index),C,U)
    csum=0
    for k in range(len(forbidden)+1):
        for sub in combinations(forbidden,k):
            d=given
            for v in sub:d*=v
            csum+=(-1)**k*(B//d-(A-1)//d)
    if quiet:return total,weak,positive,first,0
    print('forced, forbidden, target count, necessary masks, weak, aggregate hits',sorted(forced),sorted(forbidden),csum,total,weak,hits)
    print('worst / positive / first',worst,positive,first)
    print('largest weak sets by number',sorted(cand,reverse=True)[:8])
    from r08_mask_certificate import count as exact_count
    covered=0; positive_groups={}
    for k,v in sorted(prototype.items()):
        if v<=0:continue
        z=set(forbidden)
        if k:z.update(q for q in Q if q<k[0] and q not in forced)
        else:z.update(q for q in Q if q not in forced)
        n=exact_count(A,B,(2,3,5)+tuple(forced)+k,tuple(z))
        positive_groups[k]=(v,n);covered+=n
    print('whole least-extra groups and total certified',positive_groups,covered)
    return total,weak,positive,first,covered
if __name__=='__main__':
    forced=[int(q) for q in sys.argv[1].split(',') if q]
    forbidden=[int(q) for q in sys.argv[2].split(',') if q]
    if len(sys.argv)>3:
        with open(sys.argv[3],'w') as handle:main(forced,forbidden,positive_dump=handle)
    else:main(forced,forbidden)
