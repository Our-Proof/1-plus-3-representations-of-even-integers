"""Prefix lower certificates for the reflected T=25 weight, simultaneously over 32 masks."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'007'))
from r02_actual import lower_boxes,bin_minima,prime_list,SIEVE_LIMIT

def table(parts):
    ps=prime_list(SIEVE_LIMIT); cached={}
    sums={}
    for i in range(1,parts):
        h=2+2*(4*10**18-2)*i//(27*parts)
        for ap,pairs in lower_boxes(h,5000,16,ps):
            key=(len(ap),ap[-1] if ap else 0)
            if key not in cached: cached[key]=bin_minima(ap)
            for d,m in cached[key].items(): sums[d]=sums.get(d,0)+m*pairs
    return sums

if __name__=='__main__':
    parts=int(sys.argv[1])
    for d,s in sorted(table(parts).items()): print(d,s,parts)
