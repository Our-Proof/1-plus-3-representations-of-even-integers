"""Integer Selberg squares on all translates of an interval of J consecutive k."""
from math import gcd
from bisect import bisect_right
from r05_cells import L1,M1,W,reflected_ratio
import sys

def build(R,K=10**6,wheel=1):
    phi=list(range(R+1));mu=[1]*(R+1); good=[gcd(n,W*wheel)==1 for n in range(R+1)]
    for p in range(2,R+1):
        if phi[p]!=p:continue
        for n in range(p,R+1,p):
            phi[n]-=phi[n]//p;mu[n]=-mu[n]
        for n in range(p*p,R+1,p*p):good[n]=False
    ds=[d for d in range(1,R+1) if good[d]]
    den=[10**12//phi[d] for d in ds]; G=sum(den)
    ls=[]
    for d in ds:
        gd=sum(den[i] for i in range(bisect_right(ds,R//d)) if gcd(d,ds[i])==1)
        ls.append(mu[d]*(K*d*gd//(phi[d]*G)))
    assert ls[0]==K
    return ds,ls

def certify(R,heights,wheel=1):
    K=10**6;ds,ls=build(R,K,wheel)
    js=[(h+W-1)//W for h in heights]; total=[0]*len(js)
    # Distinct squarefree q=[d,e] have coefficients of mixed signs; exact combination is tighter.
    b={}
    for i,d in enumerate(ds):
        for j in range(i+1):
            e=ds[j];q=d*(e//gcd(d,e))
            b[q]=b.get(q,0)+ls[i]*ls[j]*(1+(i!=j))
    prefix=[0]
    for i in range(2*wheel):
        prefix.append(prefix[-1]+(gcd(i,wheel)==1))
    extrema={}
    def limit(j,upper):
        k,r=divmod(j,wheel)
        if r not in extrema:
            nums=[prefix[t+r]-prefix[t] for t in range(wheel)]
            extrema[r]=(min(nums),max(nums))
        return k*prefix[wheel]+extrema[r][upper]
    for q,v in b.items():
        if not v:continue
        adj=q-1 if v>0 else 0
        for i,j in enumerate(js):
            n=(j+adj)//q
            total[i]+=v*(limit(n,v>0) if wheel!=1 else n)
    reflect=reflected_ratio()
    for h,n in zip(heights,total):
        per=n//(K*K)+(R+W-1)//W
        ok=h//W-M1*per//L1
        print(R,wheel,h,ok,per,h//W-int(per*reflect),flush=True)

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('r',type=int)
    parser.add_argument('heights',type=int,nargs='+')
    parser.add_argument('--wheel',type=int,default=1)
    args=parser.parse_args()
    assert args.wheel>=1 and gcd(W,args.wheel)==1
    rest=args.wheel
    for q in range(2,min(args.r,args.wheel)+1):
        while rest%q==0: rest//=q
    assert rest==1
    certify(args.r,args.heights,args.wheel)
