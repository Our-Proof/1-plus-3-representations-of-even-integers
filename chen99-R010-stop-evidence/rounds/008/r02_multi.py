"""Certified linear combination of rough sieve constraints at several cutoffs."""
from collections import defaultdict
from itertools import product
from fractions import Fraction
from math import ceil
from pathlib import Path
import csv
import json
import sys

from r02_lp import (
    A,B,Q,SCALE,MASS_UNIT,DIR,divisor,dual_float,exact_class_cap,masks,prime_caps,
)

def inputs():
    profile=json.loads((DIR/'r02_zlower.json').read_text())
    ds=masks()
    covered={z:{d:int(profile['masks'][str(divisor(d))][i]) for d in ds}
             for i,z in enumerate(profile['z'])}
    assert covered[3000]==ds
    mass={z:m for z,q,u,m in (list(map(int,row.split())) for row
                                in (DIR/'r02_zmass.tsv').read_text().splitlines())}
    return ds,covered,mass

def getrows(h):
    ds,L,mass=inputs()
    costs={};arows={}
    prefix={r[0]:r[1:] for r in (list(map(int,line.split())) for line in (DIR/'r02_zprefix.tsv').read_text().splitlines())}
    assert set(prefix)==set(mass) and all(len(v)==32 and v[-1]==mass[z] for z,v in prefix.items())
    cells=[prime_caps(h,max(3000+h,B-B*j//32)) for j in range(32)]
    for state in product((0,1,2),repeat=5):
        yes=sum(1<<i for i,t in enumerate(state) if t==1)
        no=sum(1<<i for i,t in enumerate(state) if t==2)
        fits=[d for d in ds if d&yes==yes and not d&no]
        if not fits:continue
        weights=[cc(yes,no) for cc in cells]
        assert all(v>=w for v,w in zip(weights,weights[1:]))
        delta=[v-w for v,w in zip(weights,weights[1:]+[0])]
        for z,M in mass.items():
            r=(z,'mass',divisor(yes),divisor(no))
            costs[r]=sum(a*b for a,b in zip(delta,prefix[z]))
            arows[r]={d:L[z][d] for d in fits}
    # The verified z=3000 endpoint-adaptive rows already used by the first certificate.
    with (DIR/'r02_lp_certificate.tsv').open() as f:
        for row in csv.DictReader(f,delimiter='\t'):
            if int(row['width'])!=h or row['kind']!='mass':continue
            yes,no=int(row['yes_or_gcd']),int(row['no'])
            r=(3000,'mass',yes,no);costs[r]=int(row['upper_mass'])
            arows[r]={d:v for d,v in ds.items() if divisor(d)%yes==0
                      and all(divisor(d)%q for q in Q if no%q==0)}
    for d,v in ds.items():
        r=(3000,'population',divisor(d),1);costs[r]=v*exact_class_cap(h,d)
        arows[r]={d:v}
    return ds,costs,arows

def choose(h,ds,costs,arows):
    # Remove weaker inequalities on identical supports. This is only an
    # efficiency step in finding a certificate; every emitted row is checked.
    by_support=defaultdict(list)
    for r,a in arows.items():by_support[tuple(sorted(a))].append(r)
    keys=[]
    for same,rows in by_support.items():
        for i,r in enumerate(rows):
            dominated=False
            for j,s in enumerate(rows):
                if i==j:continue
                diffs=[costs[r]*arows[s][d]-costs[s]*arows[r][d] for d in same]
                if min(diffs)>=0 and (max(diffs)>0 or j<i):
                    dominated=True;break
            if not dominated:keys.append(r)
    matrix=[[arows[r].get(d,0)/ds[d] for d in ds] for r in keys]
    rhs=[costs[r]/(h*MASS_UNIT) for r in keys]
    obj=[MASS_UNIT/v for v in ds.values()]
    proposed=dual_float(matrix,rhs,obj)
    coef={r:ceil(t*SCALE) for r,t in zip(keys,proposed) if t>1e-12}
    for d in ds:
        missing=SCALE*MASS_UNIT-sum(n*arows[r].get(d,0) for r,n in coef.items())
        if missing<=0:continue
        row=min((r for r in keys if d in arows[r]),key=lambda r:Fraction(costs[r],arows[r][d]))
        k=arows[row][d]
        coef[row]=coef.get(row,0)+(missing+k-1)//k
    return coef

def check(h,ds,costs,arows,coef):
    assert all(isinstance(n,int) and n>0 for n in coef.values())
    assert min(sum(n*arows[r].get(d,0) for r,n in coef.items()) for d in ds)>=10**31
    return h//2-sum(n*costs[r] for r,n in coef.items())//10**31

def main():
    hs=[B-A,10**12,5*10**11,3*10**11,2*10**11,10**11,10**10,10**9]
    path=DIR/'r02_multi_certificate.tsv'
    if '--verify' in sys.argv:
        with path.open() as f:records=list(csv.DictReader(f,delimiter='\t'))
        for h in hs:
            ds,costs,arows=getrows(h)
            coef={}
            for r in records:
                if int(r['width'])!=h:continue
                key=(int(r['cutoff']),r['kind'],int(r['yes_or_gcd']),int(r['no']))
                assert key not in coef and int(r['upper_mass'])==costs[key]
                coef[key]=int(r['multiplier'])
            print(h,check(h,ds,costs,arows,coef),len(coef),flush=True)
        return
    with path.open('w') as f:
        writer=csv.writer(f,delimiter='\t',lineterminator='\n')
        writer.writerow(('width','cutoff','kind','yes_or_gcd','no','multiplier','upper_mass'))
        for h in hs:
            ds,costs,arows=getrows(h)
            coef=choose(h,ds,costs,arows)
            for key,n in sorted(coef.items()):writer.writerow((h,*key,n,costs[key]))
            f.flush()
            print(h,check(h,ds,costs,arows,coef),len(coef),flush=True)
if __name__=='__main__':main()
