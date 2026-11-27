"""Supply directed coefficients for a small scan of the taper and zero split."""
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'006'))
from r05_refine import parameters
if __name__=='__main__':
    table={}
    for T in (list(map(int,sys.argv[1:])) or [6,7,8,10,12,14,16,20,25,32,40,60,90]):
        choices={}
        for Y in sorted({max(7,round(T*t/4)) for t in (3,4,5,6,8)}):
            p=parameters(T,2,Y)
            del p['primes']
            choices[Y]=p
        # This ordering chooses a sound single Y. It affects sharpness only.
        y=min(choices,key=lambda y:choices[y]['plain']+14000*choices[y]['slope']+choices[y]['degree']//300)
        table[T]={'Y':y,'coeff':choices[y]}
    print(json.dumps(table,separators=(',',':')))
