"""Uniform divisor masks at the extended right endpoint and a rational upper bound on drift."""
from fractions import Fraction as F
from math import ceil,isqrt
from pathlib import Path
import json
from r08_drift_exact import logs,TWO
from r08_scale_masks import load,bins

HERE=Path(__file__).resolve().parent
A=401*10**16
B=402*10**16
N0=B//210*210
X=N0-2
DELTA=4*10**14//210*210
END=N0+DELTA


def drift(d):
    # Drop the favorable boundary term from partial summation. K >= 42.
    c=F(11,10)
    ld,ud=logs(d); lx,ux=logs(X); l2d,u2d=logs(2*d)
    ratio_hi=logs((ux-c)/(l2d-c))[1]
    a=d*ud/(ld-c)+isqrt(d)+1+4*d*TWO[1]/ld
    a+=F(d*X,X-d)/(lx-c)+d*(ratio_hi+TWO[1]/(l2d-c))
    return max(ceil(a/42),ceil((d+1)/(logs(d+1)[0]-c)))


def read(name):
    return json.loads((HERE/name).read_text())


if __name__=='__main__':
    poly=load(read('r08-layer402.json'))
    lower={tuple(int(x) for x in k.split(',') if int(x)):int(v)
           for k,v in read('r08-lower402.json').items()}
    lower.update({tuple(map(int,k.split(','))):int(v) for k,v in read('r08-pairs402.json').items()})
    # Include every mask whose product has a multiple in the extended interval.
    count,groups=bins(poly,N0+210,END)
    four=21416854202
    margins=[]
    for k,cap in groups.items():
        best=max(v for subset,v in lower.items() if set(subset)<=set(k))
        margins.append((best-(cap+999999)//1000000-four,k))
    margin,weakest=min(margins)
    fee=drift(DELTA)
    print('masks, groups, worst margin, class',count,len(groups),margin,weakest)
    print('first base, last target, additional count',N0,END,DELTA//210)
    print('translation cost, remaining slack',fee,margin-fee)
