"""True number of sorted distinct triples with prescribed lower long-axis prime cutoff."""
from math import isqrt
from bisect import bisect_right
from fractions import Fraction as F
from r07_unfiltered_triples import H,M,grid,pilower,piupper
TH=(10**8,5*10**8,10**9,2*10**9,8*10**9,10**10,5*10**10,10**11)

def main(den=128):
    qmax=min(isqrt(H//5001),H//(5001*TH[0]));cmax=H//5001**2
    assert qmax<TH[0]
    flags=bytearray(b'\1')*(qmax//2+1);flags[0]=0
    for p in range(3,isqrt(qmax)+1,2):
        if flags[p//2]:
            st=p*p//2;flags[st::p]=b'\0'*((len(flags)-1-st)//p+1)
    ends=grid(5000,qmax,den);cedges=grid(TH[0],cmax,den)
    counts=[flags.count(1,(l+1)//2,(r+1)//2) for l,r in zip(ends,ends[1:])];del flags
    cl=[pilower(x) for x in cedges];cu=[piupper(x) for x in cedges]
    pl=[pilower(t-1) for t in TH];pu=[piupper(t-1) for t in TH]
    lo=[0]*len(TH);hi=lo.copy()
    for i,na in enumerate(counts):
        l,u=ends[i],ends[i+1]
        for j in range(i,len(counts)):
            v,w=ends[j],ends[j+1];nb=counts[j]
            rh=H//((l+1)*(v+1));rl=H//(u*w)
            if rh<TH[0]:break
            pair=na*nb if i!=j else na*(na-1)//2
            if not pair:continue
            kh=bisect_right(cedges,rh-1);assert kh<len(cedges)
            kl=bisect_right(cedges,rl)-1
            for k,t in enumerate(TH):
                if t>rh:break
                hi[k]+=pair*max(0,cu[kh]-pl[k])
                if t<=rl and kl>=0:lo[k]+=pair*max(0,cl[kl]-pu[k])
    for t,l,u in zip(TH,lo,hi):print(t,l,u,'wheel ideal upper ratio',float(F(33*u,128*M)),flush=True)
if __name__=='__main__':main()
