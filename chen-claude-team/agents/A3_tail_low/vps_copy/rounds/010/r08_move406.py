"""A no-patch fixed-support translation of the 4.06e18 sieve."""
from pathlib import Path
from math import ceil
import sys
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'009'))
from r08_next import cert
import r08_drift_exact as d
A=402*10**16;B=406*10**16;O=B//210*210
d.N0=O
D=(int(sys.argv[1]) if len(sys.argv)>1 else 300000000000000)//210*210
m,_=cert(A,B,'r08-layer406.json','r08-lower406.json',base/'010'/'r08-full406.json',domain=(O+210,O+D))
fee=d.costs(D,True)
print('endpoint, targets, translation cost and safe remaining net',O+D,D//210,fee,m[0]-fee)
