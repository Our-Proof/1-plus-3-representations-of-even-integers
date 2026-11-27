"""Alternative true triple upper: exact a-prefix wheel maxima, fine b,c rank boxes, signed Abel c endpoints."""
from math import isqrt,prod,gcd
from bisect import bisect_left,bisect_right
from pathlib import Path
from r02_buthe_endpoints import rows,pi_new
import sys
B=401*10**16;z=5000;Q=(3,5,7,11,13);W=prod(Q);dims=[q-1 for q in Q];size=prod(dims)
step=int(sys.argv[1]) if len(sys.argv)>1 else 4
assert size==5760
source=rows(1);ends=[source[0][0]]+[r for l,r,*_ in source];assert all(a[1]==b[0] for a,b in zip(source,source[1:]))
assert ends[-1]>=B//5001**2
known={}
for l,r,w,pl,pr in source:
    for x,p in ((l,pl),(r,pr)):
        if p>=0:
            if x in known:assert known[x]==p
            known[x]=p
# Prefix grid every `step` original endpoint (dc=256), then include floor(cuberoot B).
amax=isqrt(B)
# integer cube root without large floating error
amax=1
while (2*amax)**3<=B:amax*=2
hi=2*amax
while hi-amax>1:
    m=(hi+amax)//2
    if m**3<=B:amax=m
    else:hi=m
prefix=[x for x in ends[::step] if x<=amax]
if prefix[-1]!=amax:prefix.append(amax)
assert prefix[0]==z and amax**3<=B<(amax+1)**3
comp=bytearray(amax+1)
for p in range(2,isqrt(amax)+1):
    if not comp[p]:comp[p*p::p]=b'\1'*((amax-p*p)//p+1)
pr=[p for p in range(z+1,amax+1) if not comp[p]]
# Unit CRT indexing by actual prime residues.
idx=[None]*W
for a in range(W):
    if gcd(a,W)==1:
        i=0;s=1
        for q in Q:i+=(a%q-1)*s;s*=q-1
        idx[a]=i
hist=[0]*size;pos=0

def maximum(hist):
    a=hist[:];stride=1
    for q in Q:
        n=q-1;block=n*stride
        for base in range(0,size,block):
            for off in range(stride):
                start=base+off
                ids=range(start,start+block,stride)
                total=sum(a[i] for i in ids)
                for i in ids:a[i]=total-a[i]
        stride*=n
    return max(a)
cap=[]
for x in prefix:
    while pos<len(pr) and pr[pos]<=x:
        hist[idx[pr[pos]%W]]+=1;pos+=1
    cap.append(maximum(hist))
assert cap==sorted(cap) and cap[0]==0
print('prefix stride, number endpoints, amax, prime size and max wheel count',step,len(prefix),amax,len(pr),cap[-1],flush=True)
# All b bins through upper endpoint first >= true bmax. c bins from same grid.
bmax=isqrt(B//5001);imax=bisect_left(ends,bmax)
assert imax<len(ends)
lows=[];highs=[]
for x in ends:
    if x in known:lows.append(known[x]);highs.append(known[x])
    else:
        l,h=pi_new(x);lows.append(l);highs.append(h)
ans=0;boxes=0;by_c=[0]*(len(ends)-1)
for i in range(imax):
    lb,ub=ends[i:i+2];nb=highs[i+1]-lows[i]
    if not nb:continue
    # Fixed true b in this bin, all c>=b are contained in bins j>=i.
    # For each c bin a<=min(ub,B/((lb+1)(lc+1)),amax).
    v=0;old=0
    for j in range(i,len(ends)-1):
        lc=ends[j]
        x=min(ub,amax,B//((lb+1)*(lc+1)))
        if x<=z:break
        w=cap[bisect_left(prefix,x)]
        if not w:break
        diff=old-w
        if diff:v+=diff*(highs[j] if diff>0 else lows[j])
        old=w;boxes+=1;by_c[j]+=nb*w
    else:j=len(ends)-1
    # If broke, j is first zero box's left endpoint; otherwise final c endpoint.
    v+=old*highs[j]
    assert v>=0
    ans+=nb*v
print('b bins, c boxes, triple upper',imax,boxes,ans,'comparison old',9674468736636557-ans,flush=True)
# Both per-c-bin pair upper bounds are independently valid; take smaller before the signed Abel.
combined=[];replaced=0
for j,row in enumerate(source):
    l,r,w,pl,pr=row
    new=min(w,by_c[j]);replaced+=int(new<w)
    combined.append((l,r,new,pl,pr))
from r02_buthe_endpoints import integrate
v=integrate(combined,True)
print('combined rows replaced',replaced,'triple upper',v,'saving vs original',9674468736636557-v,flush=True)
assert v<=9674468736636557
from pathlib import Path
Path(__file__).with_name(f'r02_triple_prefix_upper_{step}.tsv').write_text('c_lower\tc_upper\tnew_pair_upper\tcombined_upper\n'+''.join(f'{l}\t{r}\t{w}\t{new[2]}\n' for (l,r,*_),w,new in zip(source,by_c,combined)))
