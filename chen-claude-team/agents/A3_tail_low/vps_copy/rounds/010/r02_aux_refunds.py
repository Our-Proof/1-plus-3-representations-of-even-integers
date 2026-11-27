"""Unweighted disjoint refunds for artificial reduced classes at actual auxiliary divisors."""
from fractions import Fraction as F
from csv import DictReader
from pathlib import Path
from r02_rv_audit import ld
HERE=Path(__file__).resolve().parent
A=4*10**18-2;alpha=F(47923,10**6);d0=F('41.734214');L=4823410944433939
assert ld(F(A,3))[1]<d0 and alpha*ld(F(A,3))[0]>2
for row in DictReader((HERE/'r02_aux_refunds.tsv').open(),delimiter='\t'):
    r,l1,l80=[int(row[k]) for k in ('r','T1','T80')]
    l1=max(0,l1);l80=max(0,l80)
    v=max(F('42.84')*(alpha*l1+(1-alpha)*l80)/d0,F('42.84')*l1/d0,F('42.84')*l80/F('42.808134'))
    print('r, extra unweighted count, fraction of ideal main/(r−2)',r,v.numerator//v.denominator,float(v*(r-2)/L))
