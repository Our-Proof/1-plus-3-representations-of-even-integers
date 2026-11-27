"""Reprice the standard medium-weight and actual AP costs on round-ten log-N intervals."""
import sys
from argparse import ArgumentParser
from pathlib import Path
from decimal import Decimal as D,ROUND_CEILING
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'008'))
from r01_pure import costs

def main():
    p=ArgumentParser()
    p.add_argument('edges',nargs='+',type=int)
    p.add_argument('--step',type=D,default=D('.15'))
    p.add_argument('--bonf',action='store_true')
    args=p.parse_args()
    for first,last in zip(args.edges,args.edges[1:]):
        assert 300<=first<last<=350
        v=dict(costs(D(first),D(last),D('.093'),D('.21'),D('.496'),D('.492'),args.step,bonf=args.bonf))
        fields=[v['first extra'],v['small q extra'],v['first extra']+v['small q extra']]
        print(first,last,*[x.quantize(D('1e-9'),rounding=ROUND_CEILING) for x in fields],flush=True)
if __name__=='__main__':
    main()
