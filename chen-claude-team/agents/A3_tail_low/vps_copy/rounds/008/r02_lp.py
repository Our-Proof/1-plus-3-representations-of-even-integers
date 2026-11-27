"""Produce exact nonnegative dual certificates for the populations of failed even targets."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import ceil,prod
from pathlib import Path
import csv
import json
import sys

from r02_layers import A,B,CUT,Q,SIEVE_LIMIT,prime_caps,prime_list,upper_bad_prefixes

W=prod(Q)
SCALE=10**15
MASS_UNIT=10**16
DIR=Path(__file__).resolve().parent

@cache
def divisor(mask):
    return prod(q for i,q in enumerate(Q) if mask&(1<<i))

def masks():
    raw=json.loads((DIR/'r05_lower_masks.json').read_text())
    return {d:int(raw[str(divisor(d))]) for d in range(32) if d&15!=15}

def exact_class_cap(h,d):
    # Mobius sum, exact for the full window, uniformly upper-rounded otherwise.
    p=divisor(d)
    total=0
    for other in range(32):
        if other&d:continue
        sign=(-1)**other.bit_count(); step=2*p*divisor(other)
        if h==B-A:
            term=B//step-A//step
        else:
            term=(h+step-1)//step if sign>0 else h//step
        total+=sign*term
    return total

def rows_for(h,edges,mass,lower):
    cell=[prime_caps(h,max(CUT+h,B-e)) for e in [0]+edges[:-1]]
    costs={};covered={}
    for states in product((0,1,2),repeat=len(Q)):
        yes=sum(1<<i for i,b in enumerate(states) if b==1)
        no=sum(1<<i for i,b in enumerate(states) if b==2)
        members=[d for d in lower if d&yes==yes and not d&no]
        if not members:continue
        weights=[cc(yes,no) for cc in cell]
        assert all(a>=b for a,b in zip(weights,weights[1:]))
        row=('mass',divisor(yes),divisor(no))
        costs[row]=sum(m*(a-b) for m,a,b in zip(mass,weights,weights[1:]+[0]))
        covered[row]=members
    for d,value in lower.items():
        row=('population',divisor(d),1)
        costs[row]=value*exact_class_cap(h,d)
        covered[row]=[d]
    return costs,covered

def dual_float(A,b,obj):
    # Ordinary primal dictionary simplex, used only for proposing multipliers.
    m=len(A);n=len(obj); non=list(range(n)); base=list(range(n,n+m)); rc=obj[:]
    table=[row[:] for row in A];rhs=b[:]
    for _ in range(15000):
        possible=[j for j in range(n) if rc[j]>1e-10]
        if not possible:break
        j=min(possible,key=non.__getitem__)
        cand=[i for i in range(m) if table[i][j]>1e-10]
        assert cand
        low=min(rhs[i]/table[i][j] for i in cand)
        i=min((i for i in cand if rhs[i]/table[i][j]<low+1e-11),key=base.__getitem__)
        piv=table[i][j]; new=[v/piv for v in table[i]]; new[j]=1/piv
        new_rhs=rhs[i]/piv
        for k,row in enumerate(table):
            if k==i:continue
            v=row[j]
            if v==0:continue
            rhs[k]-=v*new_rhs
            table[k]=[a-v*b for a,b in zip(row,new)]
            table[k][j]=-v/piv
        table[i]=new;rhs[i]=new_rhs
        v=rc[j];rc=[a-v*c for a,c in zip(rc,new)];rc[j]=-v/piv
        base[i],non[j]=non[j],base[i]
    else:raise RuntimeError('pivot limit reached')
    dual=[0.]*m
    for j,var in enumerate(non):
        if var>=n:dual[var-n]=max(0.,-rc[j])
    return dual

def propose(h,costs,covered,lower):
    ds=list(lower); keys=list(costs)
    matrix=[[float(d in covered[row]) for d in ds] for row in keys]
    rhs=[costs[row]/(h*MASS_UNIT) for row in keys]
    c=[MASS_UNIT/lower[d] for d in ds]
    dual=dual_float(matrix,rhs,c)
    coef={k:ceil(SCALE*t) for k,t in zip(keys,dual) if t>1e-12}
    for d,val in lower.items():
        tally=sum(n for row,n in coef.items() if d in covered[row])
        deficit=(SCALE*MASS_UNIT+val-1)//val-tally
        if deficit>0:
            row=min((r for r in keys if d in covered[r]),key=costs.__getitem__)
            coef[row]=coef.get(row,0)+deficit
    return coef

def verify(h,coef,costs,covered,lower):
    assert all(isinstance(n,int) and n>0 for n in coef.values())
    for d,val in lower.items():
        tally=sum(n for row,n in coef.items() if d in covered[row])
        assert val*tally>=SCALE*MASS_UNIT
    return h//2-sum(costs[row]*n for row,n in coef.items())//(SCALE*MASS_UNIT)

def main():
    report=DIR/'r02_lp_certificate.tsv'
    recheck='--verify' in sys.argv
    default=[B-A,10**12,5*10**11,3*10**11,2*10**11,10**11,10**10,10**9,10**8]
    widths=[int(t) for t in sys.argv[1:] if t!='--verify'] or default
    lower=masks();edges,mass=upper_bad_prefixes(32,prime_list(SIEVE_LIMIT))
    if recheck:
        with report.open() as f:records=list(csv.DictReader(f,delimiter='\t'))
        for h in widths:
            costs,covered=rows_for(h,edges,mass,lower)
            found={}
            for r in records:
                if int(r['width'])!=h:continue
                key=r['kind'],int(r['yes_or_gcd']),int(r['no'])
                assert key not in found and int(r['upper_mass'])==costs[key]
                found[key]=int(r['multiplier'])
            print(h,verify(h,found,costs,covered,lower),len(found),flush=True)
    else:
        assert widths==default
        with report.open('w') as f:
            writer=csv.writer(f,delimiter='\t',lineterminator='\n')
            writer.writerow(['width','kind','yes_or_gcd','no','multiplier','upper_mass'])
            for h in widths:
                costs,covered=rows_for(h,edges,mass,lower)
                coef=propose(h,costs,covered,lower)
                good=verify(h,coef,costs,covered,lower)
                for key,n in sorted(coef.items()):writer.writerow([h,*key,n,costs[key]])
                f.flush()
                print(h,good,len(coef),flush=True)

if __name__=='__main__':main()
