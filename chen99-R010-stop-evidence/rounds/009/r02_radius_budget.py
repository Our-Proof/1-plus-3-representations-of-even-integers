"""Pointwise low-frequency accounting at three explicitly recomputed Selberg radii."""
from fractions import Fraction as F
from math import ceil
import json
from r02_budget import here, rows
from r02_energy_sum import integrate
def run(raw_lower):
    M=integrate(rows(1),True)+392327720112400+13515783
    hits={h:integrate(rows(h)) for h in (17,19,23,29)}
    print('rough lower, bad support, full cell lower populations',raw_lower,M,hits)
    for R in (5000,10000,20000):
        co=json.loads((here/f'r02_radius{R}.json').read_text());unit=co['scale']
        eta=raw_lower-R-ceil(F(M*co['main'][1],unit))
        upper=[]
        for h,l in hits.items():
            a,b=co['gamma'][str(h)]
            assert a<=b<0 and M>=(h-1)*l
            upper.append(ceil(F(-a*h,unit)*(F(M,h-1)-l)))
        print(R,eta,upper,eta-sum(upper))
if __name__=='__main__':
    import sys
    run(int(sys.argv[1]) if len(sys.argv)>1 else 4755384658808120)
