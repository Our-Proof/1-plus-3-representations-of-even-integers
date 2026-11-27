from r05_cubic_true_conv import Shape
from math import isqrt
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'009'))
from r02_energy_sum import pi
from fractions import Fraction as F
# Same R'' geometry, avoid importing medium loop.
flags=bytearray(b'\1')*98638; flags[:2]=b'\0\0'
for p in range(2,isqrt(98637)+1):
    if flags[p]:flags[p*p::p]=b'\0'*((98637-p*p)//p+1)
a=[n for n in range(5001,49943) if flags[n]]; b=[n for n in range(50131,98638) if flags[n]]
s=Shape((3,5,7,11,13)); AB=s.convolution(s.hist(a),s.hist(b))
lo=pi(809729490)[0]-pi(98825)[1];hi=pi(809729490)[1]-pi(98825)[0]
ml=1485*min(AB)*lo;mu=1485*max(AB)*hi
print('AB min max',min(AB),max(AB),'C lo hi',lo,hi,'wheel mass lower upper',ml,mu)
print('local proportional budget', int(F(305551331358435*ml,10004491258024397)))
