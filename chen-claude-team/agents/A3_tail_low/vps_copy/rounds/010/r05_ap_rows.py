"""Assign two distinct target residues per reduced input residue for the complementary 101 branch."""
from math import gcd
from collections import deque
from r05_rescue import W,units,assign

def ap_rows():
    old=assign();edges={t:[] for t in units}
    for s,ts in enumerate(old):
        for t in ts:
            assert gcd(s-t,W)==1
            edges[t].append(s)
    owners={};selected={t:set() for t in units}
    for t0 in units:
        for _ in range(2):
            queue=deque([t0]);prev={t0:None}
            while queue:
                t=queue.popleft()
                free=next((s for s in edges[t] if s not in owners),None)
                if free is not None:
                    s=free
                    while True:
                        owners[s]=t;selected[t].add(s)
                        if t==t0:break
                        t1,s0=prev[t];selected[t].remove(s0);t,s=t1,s0
                    break
                for s in edges[t]:
                    u=owners[s]
                    if u not in prev:prev[u]=(t,s);queue.append(u)
            else:raise AssertionError(t0)
    assert len(owners)==2*len(units) and all(len(ss)==2 for ss in selected.values())
    assert all(gcd(s-t,W)==1 and s in selected[t] for s,t in owners.items())
    print('first two-sum branch when 101 divides N, target rows, source rows',len(owners),len(selected),flush=True)
    return owners
if __name__=='__main__':ap_rows()
