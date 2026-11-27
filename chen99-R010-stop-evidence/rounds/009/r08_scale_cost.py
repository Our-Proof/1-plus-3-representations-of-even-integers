"""Count four factors and certify a short-product taper debit in a new window.

The 40,000 cutoff reuses the old integer unit-residue histograms.
The crude prefix bound uses the unrestricted cycle polynomial for every z.
"""
from decimal import Decimal,localcontext
from fractions import Fraction
from math import ceil
from pathlib import Path
import json,sys
r=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(r/'006'))
import r08_short_exact as short
import r08_weight as w
from r08_p2_fine import bounds,prime_list,SIEVE_LIMIT

def data(A,B,z,T,U):
    with localcontext() as ctx:
        ctx.prec=60
        den=Fraction(ceil(100*(Decimal(B).ln()+Decimal('1e-35'))),100)
    short.A=A;short.B=B
    w.A=A;w.B=B
    ps=prime_list(SIEVE_LIMIT)
    cells=list(bounds(z,[j*B//8+1 for j in range(1,8)]+[B],ps))
    four=cells[-1][3]
    top=w.upper_weight((32*(B-2)+33)//34,den)
    prefix=[(h-1,t) for h,_,u,v,t in cells[:-1]]
    full=w.weighted(U+four,[],prefix,top,den)
    loss=short.loss(0,128,T,17,denominator=den) if z==40000 else 0
    return dict(four=four,unweighted_triples=U,top=top,prefix=prefix,majorant=full,loss=loss,bad=full-loss)
if __name__=='__main__':print(json.dumps(data(*map(int,sys.argv[1:])),separators=(',',':')))
