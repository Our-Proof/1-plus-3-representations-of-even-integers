"""Cross-check the scale-eight table using repeated append operators of both signs."""
from collections import Counter
from math import comb,isqrt
from pathlib import Path
T,h,w=1500000,8,192
sieve=bytearray([1])*((T+1)//2)
for p in range(3,isqrt(T)+1,2):
    if sieve[p//2]:
        i=p*p//2;sieve[i::p]=bytes((len(sieve)-i-1)//p+1)
bins=Counter(((2*i+1)**h).bit_length()-1 for i in range(1,len(sieve)) if sieve[i])
def check(k,sign):
    d=isqrt(T**k)
    jmax=isqrt((3**(2*h)*T**k)//25**(2*h)).bit_length()
    assert jmax+(jmax-1)//min(bins)<(w-1)*h
    allmask=(1<<(w*jmax))-1
    E,O=1,0
    for b,m in sorted(bins.items(),reverse=True):
        cutoff=max(0,min(jmax,d.bit_length()-3*b))
        keep=(1<<(w*cutoff))-1
        shift=w*b
        e,o=E,O
        for take in range(1,min(m,(jmax-1)//b)+1):
            if sign==1:
                e,o=(o<<shift)&allmask,((e&keep)<<shift)&allmask
            else:
                e,o=((o&keep)<<shift)&allmask,(e<<shift)&allmask
            if not (e or o):break
            weight=comb(m,take)
            E+=e*weight;O+=o*weight
    return (E+O)%((1<<w)-1)
if __name__=='__main__':
    path=Path(__file__).with_name('r01_counts.tsv')
    for line in path.read_text().splitlines():
        k,hi,lo=map(int,line.split())
        assert (hi,lo)==(check(k,1),check(k,0))
        print(k,hi,lo)
