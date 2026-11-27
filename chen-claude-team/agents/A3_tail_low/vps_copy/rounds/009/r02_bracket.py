"""One-sided true-fiber bound over the complete three-, four- and five-factor population."""
from pathlib import Path
from fractions import Fraction as F
from math import ceil
import sys
import json
from r02_largec import log_bounds
from r02_gamma import gamma17
here=Path(__file__).resolve().parent
def pi(x):
    assert x>60184
    lo,hi=log_bounds(x)
    return int(x/(hi-1)),int(x/(lo-F(11,10)))
def main(den):
    j=json.loads((here/f'r02_bracket{den}.json').read_text())
    core=json.loads((here/'r02_middle.json').read_text())['parts'][:3]
    err=sum(-k['delta16_min'] for k in core)
    upper=0
    for row in j['rows']:
        lo,hi=row['lo'],row['hi']
        n=max(0,pi(hi)[1]-pi(lo)[0])
        upper+=n*max(0,row['max_M_minus_16cell'])
    # For 4 and 5 factors each new m can increase M-16 B_t by at most one.
    fourfive=392327720112400+13515783
    gamma=F(-gamma17()[0],10**15)
    all17=ceil(gamma*F(17,16)*(err+upper+fourfive))
    print('grid, core deficit cap, outer triple deficit cap, four/five-factor cap:',den,err,upper,fourfive)
    print('total one-sided conductor cost; signed budget left:',all17,149294499270416-all17)
    return all17
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
