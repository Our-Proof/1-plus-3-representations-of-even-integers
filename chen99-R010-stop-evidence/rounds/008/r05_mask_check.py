"""Check all rounded mask bounds by an independent exact integer implementation."""
from pathlib import Path
import sys,json
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'006'))
from r05_refine import parameters,integer_replay

if __name__=='__main__':
    want=json.loads((here/'r05_lower_masks.json').read_text())
    z=3000
    pars=parameters(25,z,31)
    for item in sorted(want,key=int):
        d=int(item)
        if len(sys.argv)>1 and d!=int(sys.argv[1]): continue
        skip={q for q in (3,5,7,11,13) if d%q==0}
        count=integer_replay(pars,skip,z,3 if d%3 else 1)
        assert count>=int(want[item]),(d,count,want[item])
        print(d,count,want[item],flush=True)
