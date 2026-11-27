"""Select compatible one-sided rows and integrate integer bounds for each conductor."""
from pathlib import Path
import csv
import json
import sys
from fractions import Fraction as F
from math import ceil
from r02_gamma import gamma17
from r02_budget import rows as archived_rows
from r02_energy_sum import integrate
here=Path(__file__).resolve().parent
def select(h,paths):
    data=[json.loads(Path(p).read_text()) for p in paths]
    assert all(v['h']==h for v in data)
    choose=min if h==1 else max
    rows=[]
    for line in zip(*(d['rows'] for d in data)):
        assert len({tuple(v[:2]) for v in line})==1
        strengths=[r[2] for r in line];best=choose(strengths)
        k=strengths.index(best)
        # A prime endpoint count may be known to some grids and not to others.
        pl=max(r[3] for r in line);pr=max(r[4] for r in line)
        rows.append((line[k][0],line[k][1],best,pl,pr,data[k]['db']))
    return rows

def main():
    h=int(sys.argv[1]);file=here/f'r02_moments_{h}.tsv'
    if len(sys.argv)>2:
        rows=select(h,sys.argv[2:])
        with file.open('w') as f:
            w=csv.writer(f,delimiter='\t',lineterminator='\n')
            w.writerow(('c_lower','c_upper','allowed_pairs','pi_lower_endpoint','pi_upper_endpoint','b_grid'));w.writerows(rows)
    with file.open() as f:
        data=list(csv.reader(f,delimiter='\t'));rows=[tuple(map(int,r)) for r in data[1:]]
    n=integrate(rows,upper=h==1)
    if h==1:print('whole triple upper',n);return
    gamma=F(-gamma17(h)[0],10**15)
    mass=integrate(archived_rows(1),upper=True)+392327720112400+13515783
    print('conductor, hit lower, one-sided upper at R=5000:',h,n,ceil(gamma*h*(F(mass,h-1)-n)))
if __name__=='__main__':main()
