"""Certificates matching prime residues to target residues using genuinely good local shifts."""
from collections import deque
from fractions import Fraction as F
from math import gcd,ceil
from r05_probe import MASK,W,BAD,starts,wheel,wheel_limits,OMEGA

A=4*10**18; B=401*10**16; span=12004
resmask=(1<<W)-1
units=[i for i in range(W) if gcd(i,W)==1]

def neighbor_table(n=13,cap=6):
    qualifying=wheel_limits(n,cap); table={}
    for s in range(W):
        shift=(3-s)*pow(2,-1,W)%W; allowed=(wheel>>shift)&MASK
        eligible=starts(MASK&~(allowed&BAD),n)&(qualifying>>shift)
        covered=0
        for j in range(n):covered|=eligible<<j
        rolled=(allowed&covered)<<shift
        table[s]=(rolled|(rolled>>W))&resmask
    return table


def match(table,caps):
    # Each target residue gets at most one prime residue; each prime residue has a prescribed capacity.
    free=sum(1<<u for u in caps); owners={}; selected={}
    for s in sorted(table,key=lambda x:table[x].bit_count()):
        if not free:break
        queue=deque([s]); parent={}; seen=0
        while queue:
            v=queue.popleft(); edges=table[v]
            empty=edges&free
            if empty:
                u=(empty&-empty).bit_length()-1
                if len(owners.get(u,()))+1==caps[u]:free^=1<<u
                while v!=s:
                    previous=selected[v];owners[previous].remove(v)
                    owners.setdefault(u,[]).append(v);selected[v]=u
                    u=previous;v=parent[v]
                owners.setdefault(u,[]).append(v);selected[v]=u
                break
            fresh=edges&~seen;seen|=fresh
            while fresh:
                bit=fresh&-fresh;fresh^=bit;u=bit.bit_length()-1
                for w in owners[u]:
                    if w!=s and w not in parent:
                        parent[w]=v;queue.append(w)
    assert not free and all(len(owners[u])==caps[u] for u in caps)
    assert sum(caps.values())==len(selected)
    return selected


def verify(table,chosen):
    for s,u in chosen.items():
        assert (table[s]>>u)&1
        shift=(3-s)*pow(2,-1,W)%W
        d=3+2*((u-shift)%W)
        assert d<span and 1<=OMEGA[d]<=2 and (s-d+2*u)%W==0
        assert gcd(s-d,W)==1


def run(point=None):
    table=neighbor_table()
    ordinary={s:table[s] for s in units}
    chosen=match(ordinary,{u:1 for u in units})
    verify(ordinary,chosen)
    print('ordinary bijection, ordinary rows',len(chosen),flush=True)
    # Axler (6), quoted from Broadbent et al.: log(A)>42 and log(B)<42.84.
    count=ceil((F(B-A-span)-F(24334*(A+B),10**6*42**3))*25/1071)
    print('unconditional qualifying primes in (A,B-span]',count,flush=True)
    if point is not None and point%W in chosen:
        s=point%W; u=chosen[s];sh=(3-s)*pow(2,-1,W)%W
        d=3+2*((u-sh)%W);print('ordinary rule, offset, test',d,point-d)
    for layer in range(5):
        caps={u:2+int((i-layer)%5<3) for i,u in enumerate(units)}
        chosen=match(table,caps);verify(table,chosen)
        assert len(chosen)==14976
        print('layout, assigned target residues',layer,len(chosen),flush=True)
        if point is not None and point%W in chosen:
            s=point%W;u=chosen[s];sh=(3-s)*pow(2,-1,W)%W
            d=3+2*((u-sh)%W)
            print('offset, test',d,point-d)
    print('unconditional hits on at most five tests',ceil(F(13*count,5)))


if __name__=='__main__':
    import sys
    point=int(sys.argv[1]) if len(sys.argv)>1 else None
    if point is not None:assert point%2==0 and A<point<=B
    run(point)
