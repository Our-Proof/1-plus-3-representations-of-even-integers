"""Combine certified true AP counts with the directed R=5000 Selberg coefficients."""
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import csv
from r02_energy_sum import integrate
from r02_gamma import gamma17
here=Path(__file__).resolve().parent

def rows(h):
    with (here/f'r02_moments_{h}.tsv').open() as f:
        data=csv.reader(f,delimiter='\t');next(data)
        return [tuple(map(int,row)) for row in data]

if __name__=='__main__':
    triple=integrate(rows(1),upper=True)
    M=triple+392327720112400+13515783
    main=ceil(F(M*444608462229865,10**15))
    rem=4697471219633464-5000-main
    print('ordinary triple and total upper, ideal main upper, net before frequencies:',triple,M,main,rem)
    for h in (17,19,23,29):
        l=integrate(rows(h))
        ga,gb=gamma17(h);assert ga<=gb<0
        term=ceil(F(-ga*h,10**15)*(F(M,h-1)-l))
        rem-=term
        print('h, hit lower, gamma lower / 1e15, one-sided term, running budget:',h,l,ga,term,rem)
