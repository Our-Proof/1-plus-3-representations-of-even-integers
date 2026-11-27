"""Search (not proof) for finite weighted P2 anchors with small RV collision fee."""
from math import log,isqrt
import json
from pathlib import Path
C=1.320324
M=1000
spf=list(range(M+1));omega=[0]*(M+1);sing=[1.]*(M+1)
for p in range(2,M+1):
    if spf[p]==p:
        for n in range(p*p,M+1,p):
            if spf[n]==n:spf[n]=p
for n in range(2,M+1):
    p=spf[n];k=n//p;omega[n]=1+omega[k]
    sing[n]=sing[k]*((p-1)/(p-2) if p>2 and k%p else 1)

def candidate(U,l=42.13):
    S=[n for n in range(3,U+1,2) if omega[n]<=2]
    n=len(S)
    v=l+log(2);lo=l-3*log(l+.01);A=5
    off=8*C*v*v/(lo*(lo+A))
    K=[[v if i==j else off*sing[abs(a-b)] for j,b in enumerate(S)] for i,a in enumerate(S)]
    w=[1/n]*n;g=[sum(row)/n for row in K]
    for iteration in range(10000):
        i=min(range(n),key=lambda t:g[t]);j=max((t for t in range(n) if w[t]>1e-12),key=lambda t:g[t])
        if g[j]-g[i]<1e-10:break
        slope=g[j]-g[i];curv=K[i][i]+K[j][j]-2*K[i][j]
        delta=min(w[j],slope/curv) if curv>0 else w[j]
        w[i]+=delta;w[j]-=delta
        for k in range(n):g[k]+=delta*(K[k][i]-K[k][j])
    val=sum(a*b for a,b in zip(w,g))
    W=[round(x*10**7) for x in w]
    return 2/val,{a:v for a,v in zip(S,W) if v>0},iteration
if __name__=='__main__':
    outputs=[]
    for u in [40,60,80,100,120,150,200,300,500,700,1000]:
        v,w,i=candidate(u);outputs.append((v,w));print(u,v,len(w),i,flush=True)
    v,w=max(outputs,key=lambda x:x[0]);Path(__file__).with_name('r09-weighted-anchors.json').write_text(json.dumps(w,sort_keys=True)+'\n')
