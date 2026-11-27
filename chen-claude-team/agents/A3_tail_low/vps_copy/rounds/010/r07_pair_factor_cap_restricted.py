"""Two true smallest prime factors give an alternative local rough-cap sieve.
Counts all possible sorted p<=q with p*q^2<=B, including repeated primes.
"""
from array import array
from math import isqrt
from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction as F
from r07_joint_audit import B,M,W,CLASSES,DEPTH,cap,factors
S=10**18;Z=5000

def build():
    top=isqrt(B//(Z+1));flags=bytearray(b'\1')*(top//2+1);flags[0]=0
    for p in range(3,isqrt(top)+1,2):
        if flags[p//2]:
            st=p*p//2;flags[st::p]=b'\0'*((len(flags)-1-st)//p+1)
    ps=array('I',(2*i+1 for i in range((Z+1)//2,len(flags)) if flags[i] and Z<2*i+1<=top))
    del flags
    prefix=array('Q',[0]);psum=array('Q',[0]);total=sm=0
    for p in ps:
        total+=-(-S//p);prefix.append(total);sm+=p-1;psum.append(sm)
    bins=defaultdict(lambda:[0,0,0])
    for i,p in enumerate(ps):
        if p**3>B:break
        last=bisect_right(ps,isqrt(B//p));j=i
        while j<last:
            b=(p*ps[j]).bit_length();k=min(last,bisect_right(ps,((1<<b)-1)//p))
            assert j<k
            bins[b][0]+=-(-(prefix[k]-prefix[j])//p);bins[b][1]+=k-j;bins[b][2]+=psum[k]-psum[j];j=k
    return dict(bins)

def pc(h,bins):
    fs=factors(h);opts=[]
    for row in DEPTH:
        g=row['G_lo']-sum(row['G_remove_hi'][str(p)] for p in fs)
        if g<=0:continue
        c=row['C_hi']-max((row['C_remove_lo'][str(p)] for p in fs),default=0)
        opts.append((F(CLASSES*row['scale'],W*h*g*S),F(15*c*c,g*g)))
    opts.append((F(1,h*S),F(1)))
    cost=0
    for mass,count,qminus in bins.values():
        x=B*mass-S*qminus;assert x>=0
        cost+=min(a*x+b*count for a,b in opts)
    return -(-cost.numerator//cost.denominator)
if __name__=='__main__':
    import json
    from pathlib import Path
    file=Path(__file__).with_name('r07_pair_factor_cap_restricted.json')
    bins=build() if not file.exists() else {int(k):v for k,v in json.loads(file.read_text()).items()}
    if not file.exists():file.write_text(json.dumps(bins,separators=(',',':'))+'\n')
    print('pair bins, total pairs, reciprocal mass upper',len(bins),sum(n for m,n,q in bins.values()),float(F(sum(m for m,n,q in bins.values()),S)), 'net length density',float(F(sum(B*m-S*q for m,n,q in bins.values()),B*S)),flush=True)
    hs=[17,19,31,239,4999,17*19,17*239,19*499,239*4999,4993*4999,17*19*23,17*19*239]
    for h in hs:
        old=cap(h);new=pc(h,bins);print(h,old,new,'ratio',float(F(new,old)),'density',float(F(h*new,B)),flush=True)
