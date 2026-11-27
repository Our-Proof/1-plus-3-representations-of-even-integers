"""Directed rough-integer Selberg densities for longer residue progressions."""
from math import isqrt
from bisect import bisect_left
from pathlib import Path
import json
K=10**8
levels=(1,31,59,127,251,509,1021,2039,4000,8000,12000,50000,100000,200000,500000,1000000,2000000,4000000,8000000)
ps=[p for p in range(17,5001) if all(p%d for d in range(2,isqrt(p)+1))]
def build():
    bins=[[0,0,[0]*len(ps),[0]*len(ps),0] for _ in levels]
    def visit(n,ph,sig,picked,idx):
        rec=bins[bisect_left(levels,n)]
        lo=K//ph;hi=(K+ph-1)//ph
        cl=K*sig//ph;cu=(K*sig+ph-1)//ph
        rec[0]+=lo;rec[1]+=cu;rec[4]+=1
        for i in picked:
            rec[2][i]+=hi;rec[3][i]+=cl
        maxp=levels[-1]//n
        for i in range(idx,len(ps)):
            p=ps[i]
            if p>maxp:break
            picked.append(i)
            visit(n*p,ph*(p-1),sig*(p+1),picked,i+1)
            picked.pop()
    visit(1,1,1,[],0)
    prev=None
    for r in bins:
        if prev:
            for j in (0,1,4):r[j]+=prev[j]
            for j in (2,3):
                r[j]=[x+y for x,y in zip(r[j],prev[j])]
        prev=r
    return [dict(D=d,scale=K,G_lo=a,C_hi=b,G_remove_hi=dict(zip(ps,pg)),C_remove_lo=dict(zip(ps,pc)),terms=n)
            for d,(a,b,pg,pc,n) in zip(levels,bins)]
if __name__=='__main__':
    ans=build()
    Path(__file__).with_name('r02_inner.json').write_text(json.dumps(ans,separators=(',',':'))+'\n')
    for x in ans:print(x['D'],x['terms'],x['G_lo'],x['C_hi'])
