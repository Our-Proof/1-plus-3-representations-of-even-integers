"""Directed AP capacities for one exact shared-marginal low-middle star."""
from pathlib import Path
from fractions import Fraction as F
from math import prod
import json
from r03_A12_geo_tail import caps,B0
from r03_A12_tail_kernel import PS
from r03_directional import ceilq,floorq
HERE=Path(__file__).resolve().parent
p=17; QS=[q for q in PS if 59<=q<=97]
L,U=B0[-2:]
PAIR_TS=((3,5),(3,7),(3,11),(3,13),(5,7),(5,11),(5,13),(3,),())
SINGLE_TS=((3,5,7,11),(3,5,7,13),(3,5,11,13),(3,7,11,13),
           (3,5,7),(3,5,11),(3,5,13),(3,5),(3,7),(3,11),(3,13),(5,7),(5,11),(5,13),(3,),())
T0S=((),(3,),(3,5),(3,7),(3,11),(3,13),(5,7),(5,11))
def row(ps,ts):
    h=prod(ps);out=[]
    for t in ts:
        q=h*prod(t)
        if q>100000:continue
        lo,hi,l,u=caps(q,tuple(ps)+t,L,U)
        out.append(dict(T=t,q=q,lo=lo,hi=hi,L=l,U=u))
    return dict(ps=ps,h=h,phi=prod(x-1 for x in ps),props=out)
H=sum(F(1,q-1) for q in PS);a=2-H+F(1,p-1);S=10**9
cfg={'single':[row((p,),SINGLE_TS)]+[row((q,),()) for q in QS],
     'pair':[row((p,q),PAIR_TS) for q in QS],
     'shared':row((p,),T0S)['props'],
     'sharedP':p,'coef_scale':S,'coef_lo':floorq(S*a),'coef_hi':ceilq(S*a),
     'box':'Rtri','c_low':L,'c_high':U,'product_limit':450000000,'population_ab':2650655}
(HERE/'r03_A12_star_cfg.json').write_text(json.dumps(cfg,separators=(',',':'))+'\n')
print('star',p,QS,'leaf props',sum(len(x['props']) for x in cfg['pair']),'shared groups',len(cfg['shared']))
