"""Independent integer-bitset check: each prime removes one congruence class.
A chosen class with >=2 elements saves at least one prime relative to singletons.
At any stage every unused prime can choose any one remaining position.
"""
from functools import lru_cache
from math import prod,isqrt
from r09_gap_ordinary import P
import sys

def check(n,top=89):
    ps=[q for q in range(19,top+1,2) if all(q%d for d in range(3,isqrt(q)+1,2))]
    small=[5,7,11,13]
    W=prod(small)
    masks={q:tuple(sum(1<<i for i in range(a,n,q)) for a in range(q)) for q in small+[17]+ps}
    full=(1<<n)-1
    coarse=sum((n+q-1)//q for q in ps)
    exceptional=[];covered=[];calls=0
    for a in range(W):
        base=full
        for q in small:base&=~masks[q][a%q]
        for b in range(17):
            U=base&~masks[17][b]
            if U.bit_count()>coarse:continue
            caps=[];opts=[]
            for q in ps:
                # Only classes that might save beyond the singleton baseline.
                m=tuple(x for x in (c&U for c in masks[q]) if x.bit_count()>=2)
                caps.append(max((x.bit_count() for x in m),default=1))
                if m:opts.append(m)
            if U.bit_count()>sum(caps):continue
            exceptional.append((a,b))
            # A success needs at least |U|-#primes units of savings. Choosing a
            # previously used prime costs one, removing k newly hit points saves k-1.
            opts.sort(key=lambda x:len(x))
            @lru_cache(None)
            def search(i,remain,need):
                nonlocal calls
                calls+=1
                if need<=0:return True
                if i==len(opts):return False
                possible=sum(max((max(0,(m&remain).bit_count()-1) for m in col),default=0) for col in opts[i:])
                if possible<need:return False
                for m in opts[i]:
                    hit=(m&remain).bit_count()
                    if hit>=2 and search(i+1,remain&~m,need-hit+1):return True
                return search(i+1,remain,need)
            if search(0,U,U.bit_count()-len(ps)):covered.append((a,b))
    return n,top,len(exceptional),calls,covered

if __name__=='__main__':
    if '--extended' in sys.argv:print(check(81,103),flush=True)
    else:
        for n in map(int,sys.argv[1:] or [60,59]):print(check(n),flush=True)
