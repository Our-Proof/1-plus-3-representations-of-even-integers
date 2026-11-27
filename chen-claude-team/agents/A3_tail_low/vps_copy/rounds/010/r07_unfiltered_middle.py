"""Directed genuine triple-population shares by disjoint middle-prime slabs."""
from math import isqrt
from bisect import bisect_right
from r07_unfiltered_triples import H,M,grid,pilower,piupper
from fractions import Fraction as F
CUT=(5000,15000,30000,50000,100000,200000,500000,1000000,2000000,5000000,10000000,20000000)
def run(den=128):
    qmax=isqrt(H//5001);cmax=H//5001**2;cuts=CUT+(qmax,);edges=sorted(set(grid(5000,qmax,den)+list(cuts)))
    flags=bytearray(b'\1')*(qmax//2+1);flags[0]=0
    for p in range(3,isqrt(qmax)+1,2):
        if flags[p//2]:
            st=p*p//2;flags[st::p]=b'\0'*((len(flags)-1-st)//p+1)
    counts=[];pi=[1+flags.count(1,1,2500)]
    for l,r in zip(edges,edges[1:]):
        n=flags.count(1,(l+1)//2,(r+1)//2);counts.append(n);pi.append(pi[-1]+n)
    ce=grid(5000,cmax,den)
    cl=[1+flags.count(1,1,(x+1)//2) if x<=60184 else pilower(x) for x in ce];cu=[1+flags.count(1,1,(x+1)//2) if x<=60184 else piupper(x) for x in ce]
    del flags
    lo=[0]*(len(cuts)-1);hi=lo.copy();grp=[bisect_right(cuts,v)-1 for v in edges[:-1]]
    for i,na in enumerate(counts):
        l,u=edges[i],edges[i+1]
        if (l+1)**3>H:break
        for j in range(i,len(counts)):
            v,w=edges[j],edges[j+1];nb=counts[j];rh=H//((l+1)*(v+1));rl=H//(u*w)
            if rh<=v:break
            pair=na*nb if j>i else na*(na-1)//2
            if not pair:continue
            g=grp[j];kh=bisect_right(ce,rh-1)
            hi[g]+=pair*max(0,cu[kh]-pi[j])
            if rl>w:
                kl=bisect_right(ce,rl)-1
                lo[g]+=pair*max(0,cl[kl]-pi[j+1])
    for k,(a,b) in enumerate(zip(lo,hi)):
        print(cuts[k],cuts[k+1],a,b,'ideal wheel upper relative M',float(F(33*b,128*M)))
    print('total',sum(lo),sum(hi))
if __name__=='__main__':run()
