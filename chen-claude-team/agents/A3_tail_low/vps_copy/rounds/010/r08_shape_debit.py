"""Exact superlevel enclosure for changing T=8 to a larger taper."""
from pathlib import Path
from fractions import Fraction as F
from math import ceil
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'009'))
from r08_layers import config
A,B,z=401*10**16,402*10**16,40000
def parameters(T):
    assert T>8
    top=ceil((B-2)/F(5))+3
    # Cumulative pi data may use the short maximum; all true eligible m<top.
    c=config(top-1,top,z,8)
    c.update(A=str(A),T=T-10)
    lim=F(T-8,T+2)
    edges=[int(10**6*lim*i/64) for i in range(64)]+[ceil(10**6*lim)]
    layers=[]
    for s,h in zip(edges,edges[1:]):
        upper=ceil(2+F(B-2,5)*(1-F(s,10**6)))
        layers.append([s,h-s,str(top-upper)])
    c['layers']=layers
    return c
if __name__=='__main__':print(json.dumps(parameters(int(sys.argv[1])),separators=(',',':')))
