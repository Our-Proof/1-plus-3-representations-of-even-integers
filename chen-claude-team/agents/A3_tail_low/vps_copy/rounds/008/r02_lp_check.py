"""Check the integer dual inequalities in the TSV with the 32 certified lower masses."""
import csv
import json
from math import gcd
from pathlib import Path

directory=Path(__file__).resolve().parent
lower={int(d):int(v) for d,v in json.loads((directory/'r05_lower_masks.json').read_text()).items() if int(d)%1155}
with (directory/'r02_lp_certificate.tsv').open() as f:
    records=list(csv.DictReader(f,delimiter='\t'))
for h in sorted({int(r['width']) for r in records},reverse=True):
    rows=[r for r in records if int(r['width'])==h]
    total=0
    coverage={d:0 for d in lower}
    for row in rows:
        kind=row['kind'];yes,no,weight,cost=(int(row[k]) for k in ('yes_or_gcd','no','multiplier','upper_mass'))
        assert weight>0 and cost>=0 and kind in ('mass','population')
        for d in lower:
            compatible=d==yes if kind=='population' else (d%yes==0 and gcd(d,no)==1)
            if compatible:coverage[d]+=weight
        total+=weight*cost
    assert min(coverage[d]*lower[d] for d in lower)>=10**31
    print(h,h//2-total//10**31,len(rows))

# A feasible integer population gives the reverse limit for the very same rows.
from fractions import Fraction
from math import prod
W=15015
M=46125954915142256
h=10**16
A=4*10**18
B=A+h
xs={}
for d,val in lower.items():
    rho=Fraction(prod(q-2 for q in (3,5,7,11,13) if d%q),5760)
    e_count=sum((B-r)//(2*W)-(A-r)//(2*W) for r in range(0,2*W,2) if gcd(r,W)==d)
    xs[d]=min(e_count,int(M*h*rho*25/(1071*val)))
print('Feasible hypothetical failures, D=1 and total; ceiling on full-window guarantee:',xs[1],sum(xs.values()),h//2-sum(xs.values()))

profiles=json.loads((directory/'r02_zlower.json').read_text())
with (directory/'r02_multi_certificate.tsv').open() as f:
    records=list(csv.DictReader(f,delimiter='\t'))
for h in sorted({int(r['width']) for r in records},reverse=True):
    selected=[r for r in records if int(r['width'])==h]
    cover={d:0 for d in lower}
    total=0
    for row in selected:
        z,yes,no,n,cost=(int(row[k]) for k in ('cutoff','yes_or_gcd','no','multiplier','upper_mass'))
        index=profiles['z'].index(z)
        assert n>0 and cost>=0 and row['kind'] in ('mass','population')
        for d in cover:
            match=d==yes if row['kind']=='population' else (d%yes==0 and gcd(d,no)==1)
            if match:cover[d]+=n*int(profiles['masks'][str(d)][index])
        total+=n*cost
    assert min(cover.values())>=10**31
    print('multiple cutoffs:',h,h//2-total//10**31,len(selected))
