"""Closed-box upper and lower signed Rosser gaps, including the q baseline."""
from argparse import ArgumentParser
from decimal import Decimal as D
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'008'))
from r06_large_gap import costs

def gross(left,right,step):
    a=D('.093');c=D('.21')
    assert 275<=left<=right
    v=D('1e-5') if left<350 else D('1e-6')
    z=a*left
    q=costs(left,right,a,D('.492'),step,c,True)
    low=costs(left,right,a,D('.496'),step,c,False)
    qmass=((c/a).ln()+D('.25')*z*(-z/2).exp())/(1-(-z).exp())
    margin=((1-2*(-left).exp())*(1-v)*(1-low)/2-(1+v)*(q+qmass)/4)/a
    return q,low,margin-D('1e-28')

if __name__=='__main__':
    p=ArgumentParser();p.add_argument('edges',nargs='+',type=D)
    p.add_argument('--step',type=D,default=D('.25'))
    v=p.parse_args()
    for l,r in zip(v.edges,v.edges[1:]):print(l,r,*gross(l,r,v.step),flush=True)
