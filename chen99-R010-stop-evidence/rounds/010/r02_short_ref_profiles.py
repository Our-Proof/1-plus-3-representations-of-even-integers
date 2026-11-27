"""Generate original common-kernel envelope inputs for wider T=2,4 references."""
import sys,json
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/'009'),str(HERE.parent/'006')]
from r02_envelopes import items
from r05_envelopes import envelope
from r05_refine import parameters
p=parameters(32,5000,38)
ans={}
for base in (1,2,4,80):
    ans[base]={'span':p['span'],'primes':p['primes'],'lo':[envelope(base,t,y,True) for t,y in items],'hi':[envelope(base,t,y,False) for t,y in items]}
print(json.dumps(ans,separators=(',',':')))
