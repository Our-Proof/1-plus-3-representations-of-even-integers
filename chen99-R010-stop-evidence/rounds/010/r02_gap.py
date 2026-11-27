"""Count structurally possible conductors left after disjoint pointwise charges."""
from math import gcd
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'009'))
from r07_spectral_tail import R,weights
def marks():
    bits=bytearray((R*R+8)//8)
    ds=[r[0] for r in weights()]
    for i,a in enumerate(ds):
        for b in ds[:i+1]:
            if gcd(a,b)==1:
                h=a*b
                bits[h//8]|=1<<(h%8)
    return bits
def count(bits,l,r):
    if r<l:return 0
    if l//8==r//8:
        return ((bits[l//8]>>(l%8))&((1<<(r-l+1))-1)).bit_count()
    n=(bits[l//8]>>(l%8)).bit_count()+(bits[r//8]&((1<<(r%8+1))-1)).bit_count()
    view=memoryview(bits)
    for k in range(l//8+1,r//8,131072):
        n+=int.from_bytes(view[k:min(r//8,k+131072)],'little').bit_count()
    return n
def run(intervals):
    bits=marks()
    start=2;total=paid=0
    for l,r in sorted(intervals):
        assert start<=l<=r<=R*R
        n=count(bits,start,l-1);total+=n
        if start<l:print('unsettled',start,l-1,n)
        n=count(bits,l,r);total+=n;paid+=n
        print('charged',l,r,n)
        start=r+1
    n=count(bits,start,R*R);total+=n
    if start<=R*R:print('unsettled',start,R*R,n)
    print('all support, charged, remaining',total,paid,total-paid)
if __name__=='__main__':
    xs=list(map(int,sys.argv[1:]))
    assert len(xs)%2==0
    run(list(zip(xs[::2],xs[1::2])))
