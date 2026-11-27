"""Combine every conductor in a closed band and jointly bill shared-prime triples."""
from bisect import bisect_left,bisect_right
from fractions import Fraction as F
from itertools import combinations,product
from math import gcd,prod,ceil
from collections import defaultdict
from functools import cache
import csv
from r02_joint import cap,M,HERE,K
from r02_band import DS,primes
from r07_transition import cell_cost

@cache
def data(p,a,b):
    hs=(p,a,b);h=prod(hs);ph=prod(q-1 for q in hs)
    u=F(ph+1,ph)*M+sum((x*y-x-y)*cap(x*y) for x,y in combinations(hs,2))
    folded=max([F(q,q-1)*M for q in hs]+[
        F((x-1)*(y-1)-1,(x-1)*(y-1))*M+(x*y-x-y)*cap(x*y) for x,y in combinations(hs,2)])
    return u,folded,cap(p*a)+cap(p*b)

def shared(p,group):
    # Each line (a,b,g,h) represents a negative triple gamma of modulus p*a*b.
    G=sum(r[2] for r in group)
    rows=[data(p,a,b) for a,b,g,h in group]
    V=sum(row[2] for row in rows)
    unordered=0
    for i,j in combinations(range(len(rows)),2):
        for a,b in product(group[i][:2],group[j][:2]):
            assert a!=b
            unordered+=cap(p*a*b)
    improve=p*(sum((G-g)*row[2] for (_,_,g,_),row in zip(group,rows))-G*unordered)
    if improve<=0:return None
    for (a,b,g,h),(u,fold,v) in zip(group,rows):
        if min(g*x*(p-1)-p*G for x in (a,b))<0 or g*h<g*(a+b)+p*G:return None
        # Dropping a folded triple cannot discard more than its incident positive savings.
        if g*(u-fold)<p*(g*(V-v)+(G-g)*v):return None
    basic=sum(r[2]*row[0] for r,row in zip(group,rows))
    return ceil(basic-improve),int(improve)
def run(lo,hi):
    assert 20000**2<17*lo
    ds=[row[0] for row in DS];wt={r[0]:r[1] for r in DS}
    co=defaultdict(int)
    for d in ds:
        for e in ds[bisect_left(ds,max(d,(lo+d-1)//d)):bisect_right(ds,hi//d)]:
            if gcd(d,e)==1:co[d*e]+=wt[d]*wt[e]*(1+(d!=e))
    separate={};classes=defaultdict(list);local=0
    for h,v in sorted(co.items()):
        if not v:continue
        fs=primes(h);sgn=1 if v>0 else -1
        g=F(abs(v),K*K*h);phi=prod(q-1 for q in fs)
        indiv=ceil(g*max(cell_cost(fs,sgn,cap(h),mask) for mask in range(1<<len(fs)))/phi)
        local+=indiv
        if len(fs)==3 and min(fs)>=53 and sgn<0:
            a,p,b=fs
            u,fold,_=data(p,a,b)
            indiv=min(indiv,ceil(max(u,fold)*g))
            classes[p].append((a,b,g,h))
        separate[h]=indiv
    groups=[]
    for p,lines in sorted(classes.items()):
        active=[]
        for line in lines:
            a,b=line[:2]
            for members,used in active:
                if len(members)<12 and a not in used and b not in used:
                    members.append(line);used.update((a,b));break
            else:active.append(([line],{a,b}))
        for members,_ in active:
            todo=[members]
            while todo:
                part=todo.pop()
                if len(part)<2:continue
                opt=shared(p,part)
                old=sum(separate[r[3]] for r in part)
                if opt and opt[0]<old:
                    groups.append((p,tuple(r[3] for r in part),old,opt[0],opt[1]))
                else:
                    k=len(part)//2;todo.extend((part[:k],part[k:]))
    with (HERE/'r02_joint_block.tsv').open('w') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(('shared_prime','denominators','separate','joint','phase_saving_floor'))
        for p,hs,old,new,v in groups:w.writerow((p,','.join(map(str,hs)),old,new,v))
    charged=sum(separate.values());saving=sum(old-new for _,_,old,new,_ in groups)
    print('band, support, old_cell_only, optimized_separately, jointly, gain_from_coupling',lo,hi,len(separate),local,charged,charged-saving,saving)
    print('number groups, jointly covered, max group size',len(groups),sum(len(g[1]) for g in groups),max((len(g[1]) for g in groups),default=0))
if __name__=='__main__':run(30900000,30999999)
