"""Directed BMOR AP capacities for exact low-conductor true triangle V8 batch."""
from itertools import combinations
from math import prod
from pathlib import Path
import json
from r03_A12_geo_tail import caps,B0
from r03_A12_tail_kernel import PS
HERE=Path(__file__).resolve().parent
L,U=B0[-2:]
SINGLES=[p for p in PS if p<=97]
PAIRS=[(p,q) for p,q in combinations(PS,2) if p*q<=1000]
TS=((3,5,7,11),(3,5,7,13),(3,5,11,13),(3,7,11,13),(3,5,7),(3,5,11),(3,5,13),(3,7),(5,7),(3,5),())
TP=((3,5,7),(3,5,11),(3,5,13),(3,7),(5,7),(3,5),())
def row(ps):
    h=prod(ps);out=[]
    for t in (TS if len(ps)==1 else TP):
        q=h*prod(t)
        if q>100000:continue
        lo,hi,l,u=caps(q,tuple(ps)+t,L,U)
        out.append({'T':t,'q':q,'lo':lo,'hi':hi,'L':l,'U':u})
    return {'ps':ps,'h':h,'phi':prod(p-1 for p in ps),'props':out}
cfg={'single':[row((p,)) for p in SINGLES],'pair':[row((p,q)) for p,q in PAIRS],
     'box':'Rtri','c_low':L,'c_high':U,'product_limit':450000000,'population_ab':2650655}
(HERE/'r03_A12_lowbatch_caps.json').write_text(json.dumps(cfg,separators=(',',':'))+'\n')
print('singles,pairs,proposals',len(cfg['single']),len(cfg['pair']),sum(len(x['props']) for x in cfg['single']+cfg['pair']))
