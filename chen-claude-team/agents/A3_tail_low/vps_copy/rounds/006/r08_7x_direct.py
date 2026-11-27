"""Replay direct weighted minima after the appropriate short-product loss."""
import json
from pathlib import Path
from r08_taper_edges import correction
from r08_short import deficit
from r08_short_exact import loss
root=Path(__file__).parent
def read(name): return json.loads((root/name).read_text())
raw=read('r08_7x_direct.json')['bins']
short_pair=read('r08_7x_t16_pairs.json')
for p,T,base in [(37,32,8118706416010368),(41,32,8061407001330816),
                 (43,25,8052701042459776),(47,16,7994107845313664),
                 (53,16,7941986247672960)]:
    if p in (37,41,43):
        lows=read(f'r08_7x{p}_lower.json')
    else:
        lows={k.split(',')[1]:v for k,v in short_pair.items() if k.startswith(f'{p},')}
    if p==37:
        subtract=correction()
    elif p==41:
        subtract=deficit({41})
    else:
        subtract=loss(p,128,T)
    result=[]
    for key,(v,F) in raw.items():
        a,b=map(int,key.split(','))
        if a!=p:continue
        lower=int(lows.get(str(b),base))
        upper=int(v)+21416841962-subtract
        result.append((lower-upper,lower,upper,F))
    print(p,T,subtract,min(result),flush=True)
