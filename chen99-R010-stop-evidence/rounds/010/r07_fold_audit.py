"""Check the 12-leaf negative-triple example and all disjoint group credits in the adjacent block."""
from itertools import combinations,product
from fractions import Fraction as F
from math import prod,ceil
from csv import DictReader
from r07_joint_audit import HERE,cap,M,L,factors,scalar
def main():
    rows=list(DictReader((HERE/'r02_joint_block.tsv').open(),delimiter='\t'))
    seen=set();delta=0
    for row in rows:
        hs=list(map(int,row['denominators'].split(',')))
        assert not seen.intersection(hs)
        seen.update(hs)
        delta+=int(row['separate'])-int(row['joint'])
    row=next(r for r in rows if r['shared_prime']=='167' and r['denominators'].count(',')==11)
    hs=list(map(int,row['denominators'].split(',')))
    p=167;groups=[]
    for h in hs:
        fs=factors(h);assert p in fs
        leaves=tuple(q for q in fs if q!=p)
        a,b=leaves
        ds=[prod(s) for k in range(4) for s in combinations(fs,k)]
        g=-sum(L[d]*L[h//d] for d in ds if d in L and h//d in L)/h
        assert g>0
        u=g*M*(1+F(1,prod(q-1 for q in fs)))+sum(g*(x*y-x-y)*cap(x*y) for x,y in combinations(fs,2))
        fold=max([g*M*F(x,x-1) for x in fs]+[scalar(x,y,g) for x,y in combinations(fs,2)])
        groups.append((leaves,g,u,fold,cap(p*a)+cap(p*b)))
    G=sum(g for _,g,_,_,_ in groups);vtotal=sum(v for _,_,_,_,v in groups)
    base=sum(u for _,_,u,_,_ in groups)
    pairs=sum(cap(p*a*b) for l,m in combinations(groups,2) for a,b in product(l[0],m[0]))
    refund=p*(sum((G-g)*v for _,g,_,_,v in groups)-G*pairs)
    fold_slack=[]
    for (a,b),g,u,fold,v in groups:
        assert (p-1)*min(a,b)*g>=p*G and p*a*b*g>=g*(a+b)+p*G
        fold_slack.append(u-fold-p*(g*(vtotal-v)+(G-g)*v))
    assert min(fold_slack)>=0 and ceil(base-refund)<=int(row['joint'])
    print('disjoint groups, covered conductors, aggregate integer credit',len(rows),len(seen),delta)
    print('p=167 joint, independent ceiling, minimum folded slack',ceil(base-refund),int(row['joint']),min(fold_slack)//1)
if __name__=='__main__':main()
