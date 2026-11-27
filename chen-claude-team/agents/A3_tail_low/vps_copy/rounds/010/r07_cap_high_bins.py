"""Merge exact beta_h and improve direct high-degree caps via fine h bins and actual small factors."""
from fractions import Fraction as F
from itertools import groupby
from collections import defaultdict
from math import gcd,ceil,prod
from r07_joint_audit import L,DEPTH,CFGS,M,B,W,CLASSES,factors
from r07_cap_pair_moment import coefficients,LIMIT
K=10**6;R=20000;DS=10**12;QS=10**18
LIMIT-=R
DROWS=[r for r in DEPTH if r['D'] in (1,31,59,127)]
MAXD=max(r['D'] for r in DROWS)
def cdiv(a,b):return -(-a//b)
def upper_h(h):
    s=h.bit_length()-1;base=1<<s;j=(h-base)*8//base
    return min(R*R,base*(9+j)//8)

def group_options(v):
    ps=factors(v);opts=[]
    for row in DROWS:
        g=row['G_lo']-sum(row['G_remove_hi'][str(p)] for p in ps)
        c=row['C_hi']-max((row['C_remove_lo'][str(p)] for p in ps),default=0)
        if g>0:opts.append((g,c,row['scale']))
    allcfg=[]
    for cfg in CFGS:
        q,j=cfg['Q'],cfg['J']
        bins=[]
        for mass,count in cfg['bins'].values():
            bins.append([(cdiv(DS*CLASSES*mass*u,W*g*q*j),cdiv(DS*15*c*c*count,g*g*j)) for g,c,u in opts])
        allcfg.append((cdiv(DS*cfg['recips'],q*j),cdiv(DS*cfg['repeats'],j),bins))
    return allcfg

def group_density(opts,h):
    return min(a+cdiv(b*h,B)+sum(min(x+cdiv(y*h,B) for x,y in row) for row in bins) for a,b,bins in opts)

def run():
    P=sorted({p for d in L for p in factors(d)});idx={p:i for i,p in enumerate(P)}
    rows=[]
    for d,v in L.items():
        ps=factors(d);mask=sum(1<<idx[p] for p in ps);vsmall=prod(p for p in ps if p<=MAXD)
        rows.append((d,int(K*v),mask,vsmall))
    beta={};small={}
    for i,(d,l,mask,v) in enumerate(rows):
        for e,k,mask2,w in rows[:i]:
            if (mask|mask2).bit_count()<4:continue
            h=d*e//gcd(d,e)
            if h not in beta:small[h]=v*w//gcd(v,w)
            beta[h]=beta.get(h,0)+2*l*k
    print('merged high moduli',len(beta),flush=True)
    groups=defaultdict(int);n=0
    for h,b in beta.items():
        if b<=0:continue
        key=small[h],upper_h(h)
        groups[key]+=cdiv(b*QS,h);n+=1
    del beta,small
    print('positive beta, groups, distinct v',n,len(groups),len({v for v,h in groups}),flush=True)
    total=0;den=K*K*DS*QS
    for v,it in groupby(sorted(groups),key=lambda x:x[0]):
        opts=group_options(v)
        for _,h in it:
            density=group_density(opts,h)
            total+=cdiv(B*density*groups[v,h],den)
    print('all positive high cost',total,flush=True)
    C=coefficients();low=M*sum(C[:3]);ideal=-M*C[3]
    gap=low+total-LIMIT;need=gap.numerator//gap.denominator+1
    print('Cubic refund needed, ideal refund ceil, ratio',need,ceil(ideal),float(F(need)/ideal),flush=True)
    print('margin if true cubic ideal',LIMIT-ceil(low-ideal+total),flush=True)
if __name__=='__main__':run()
