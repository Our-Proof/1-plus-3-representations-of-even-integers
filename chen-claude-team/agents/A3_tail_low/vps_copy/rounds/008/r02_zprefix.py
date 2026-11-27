"""Rebuild all 32 cumulative mass upper bounds for each cutoff."""
from pathlib import Path
import sys
from r02_weighted_average import A,B,SIEVE_LIMIT,lower_boxes,prime_list,tail

def prefixes(z,ps,den=128,steps=32,T=25):
    assert z**6>B
    edges=[B*j//steps for j in range(1,steps+1)]
    gross=[sum(row) for row in zip(*(tail(ps,z,k,edges,den) for k in (3,4,5)))]
    thresholds=[2*(A-2)*j//((T+2)*16) for j in range(1,16)]
    cuts={min(e,t) for e in edges for t in thresholds}
    low={t:(sum(len(ap)*n for ap,n in lower_boxes(t,z,32,ps))
            if (z*33)**3<=t*32**3 else 0) for t in cuts}
    result=[u-sum(low[min(e,t)] for t in thresholds)//16 for e,u in zip(edges,gross)]
    assert all(p<=q for p,q in zip(result,result[1:]))
    return edges,result

if __name__=='__main__':
    ps=prime_list(SIEVE_LIMIT)
    for z in map(int,sys.argv[1:]):
        edges,masses=prefixes(z,ps)
        print(z,*masses,flush=True)
