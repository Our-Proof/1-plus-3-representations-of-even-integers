"""Split the local rough cap by the genuine prime factors of each bad m."""
from bisect import bisect_left
from math import isqrt
from pathlib import Path
import json
import sys
from r07_rough_cap import iroot
B=4010000000000000000
J=32;Q=10**15;Y=8000000
def data():
    cuts=sorted(iroot((Y**J*B**j-1)//Y**(3*j),J) for j in range(J))
    flags=bytearray(b'\1')*(Y+1);flags[:2]=b'\0\0'
    for r in range(2,isqrt(Y)+1):
        if flags[r]:flags[r*r::r]=b'\0'*((Y-r*r)//r+1)
    bins={};reps=recips=0
    for r in range(5001,Y):
        if not flags[r]:continue
        w=J-bisect_left(cuts,r)
        k=bins.setdefault(r.bit_length(),[0,0])
        k[0]+=w*((Q+r-1)//r);k[1]+=w
        recips+=w*((Q+r*(r-1)-1)//(r*(r-1)))
        n=r*r
        while n<=B:
            reps+=w
            n*=r
    return dict(J=J,Q=Q,bins=bins,recips=recips,repeats=reps)
if __name__=='__main__':
    if len(sys.argv)>1:
        Y,J=map(int,sys.argv[1:3])
    name='r02_factor_cap.json' if len(sys.argv)==1 else f'r02_factor_cap_{Y}_{J}.json'
    p=Path(__file__).with_name(name)
    p.write_text(json.dumps(data(),separators=(',',':'))+'\n')
