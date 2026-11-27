"""Conservative direct high-order cost, using only stored unconditional rough capacities.
No shifted prime distribution assumptions for h of order >=4. A positive-pair bound,
not a Fourier phase sum. All rounding is upward; density tables group nearby h and G.
"""
from fractions import Fraction as F
from itertools import combinations
from math import gcd,ceil,prod
from r07_joint_audit import L,DEPTH,CFGS,M,B,W,CLASSES,factors
from r07_cap_pair_moment import coefficients,LIMIT
from collections import defaultdict
DENS=10**9;GS=100;K=10**6;R=20000
DROWS=[r for r in DEPTH if r['D'] in (1,31,59,127,251,509,1021)]
# Every positive-weight pair can use the same selected D for all weighted prime boxes,
# with exact unrounded main and endpoint terms. Quantize G down to 1/100 and h up to dyadic.
def tables():
    confs=[]
    for c in CFGS:
        m=sum(x[0] for x in c['bins'].values());n=sum(x[1] for x in c['bins'].values())
        confs.append((F(m,c['J']*c['Q']),F(n,c['J']),F(c['recips'],c['J']*c['Q']),F(c['repeats'],c['J'])))
    ans={}
    for row in DROWS:
        C=F(row['C_hi'],row['scale'])
        for bits in range(18,30):
            hhi=min(1<<bits,R*R);v=[DENS]*300
            for j in range(1, min(299,GS*row['G_lo']//row['scale'])+1):
                G=F(j,GS)
                v[j]=ceil(DENS*min(F(CLASSES,W)*m/G+r+F(hhi,B)*(15*n*(C/G)**2+q) for m,n,r,q in confs))
            ans[row['D'],bits]=v
    return ans

def run():
    tab=tables();P=sorted({p for d in L for p in factors(d)});idx={p:i for i,p in enumerate(P)}
    rows=[]
    for d,v in L.items():
        ps=factors(d);mask=sum(1<<idx[p] for p in ps)
        losses=tuple(sum(r['G_remove_hi'][str(p)] for p in ps) for r in DROWS)
        rows.append((d,int(K*v),mask,losses))
    drows=[r['D'] for r in DROWS];gbase=tuple(r['G_lo'] for r in DROWS);gscale=tuple(r['scale']//GS for r in DROWS)
    # Store one valid density upper for each h from its first positive representation, and exact signed beta.
    # Each floor of the adjusted G includes possible double exclusion and is therefore safe.
    beta={};dmax={};counts=defaultdict(int)
    for i,(d,l,mask,loss) in enumerate(rows):
        for e,k,mask2,loss2 in rows[:i]:
            order=(mask|mask2).bit_count()
            if order<4:continue
            h=d*e//gcd(d,e)
            assert h>R
            beta[h]=beta.get(h,0)+2*l*k
            if l*k<=0:continue
            if h in dmax:continue
            bits=h.bit_length();dens=DENS
            for j in range(len(DROWS)):
                g=(gbase[j]-loss[j]-loss2[j])//gscale[j]
                if g>0:dens=min(dens,tab[drows[j],bits][g])
            assert dens<DENS
            dmax[h]=dens
    total=0;counts=defaultdict(int);money=defaultdict(int)
    for h,n in beta.items():
        if n<=0:continue
        den=h*K*K*DENS
        cost=-(-n*B*dmax[h]//den)
        total+=cost;key=h.bit_length();counts[key]+=1;money[key]+=cost
    print('high denominator count, positive beta count',len(beta),sum(counts.values()),flush=True)
    print('all positive high cost',total,flush=True)
    for k in sorted(counts):print('dyadic',k,counts[k],money[k],flush=True)
    C=coefficients();T3=-C[3];low=M*sum(C[:3]);ideal=M*T3
    need=ceil(low+total-LIMIT)
    print('cubic weighted refund needed, ideal refund ceil, ratio',need,ceil(ideal),float(F(need)/ideal),flush=True)
    print('margin if true cubic ideal',LIMIT-ceil(low-ideal+total),flush=True)
if __name__=='__main__':run()
