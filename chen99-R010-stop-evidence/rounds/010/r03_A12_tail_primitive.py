"""Subtract the guaranteed principal-h Fourier mass before aggregate Cauchy."""
from itertools import combinations
from bisect import bisect_right
from fractions import Fraction as F
from r03_A12_tail_kernel import NA,NC,LA,LC,PS,PH,kcap,rt
from r03_A12_tail_paircap import CUTS,cenergy
CLO=129125347
ML=161901442695532
M=10004491258024397
BUDGET=305551331358435

def main():
    rows=[[0]*5 for _ in range(len(CUTS)-1)]
    for p,q in combinations(PS,2):
        h=p*q;i=bisect_right(CUTS,h)-1
        if i<0 or i>=len(rows):continue
        phi=(p-1)*(q-1)
        ab=NA*kcap(LA//h+1);c,_=cenergy(h)
        # Per-h normalized energy times PH includes wheel-principal/h-principal
        # mass 1485*|S|^2/phi(h), which never occurs in primitive h.
        a=ab-(1485*NA*NA)//phi
        c1=c-(1485*CLO*CLO)//phi
        assert a>=0 and c1>=0
        row=rows[i];row[0]+=1;row[1]+=a;row[2]+=c1;row[3]+=ab;row[4]+=c
    local_budget=F(BUDGET*ML,M)
    print('global budget',BUDGET,'M',M,'box proportional budget',int(local_budget))
    for i,(n,a,c,ab,c0) in enumerate(rows):
        v=(rt(a*c)+PH-1)//PH;orig=(rt(ab*c0)+PH-1)//PH
        print('band',CUTS[i],CUTS[i+1],n,'primitive cap',v,'old',orig,
            'saved',orig-v,'energy A,C',a,c)
    for i in range(len(rows)):
        v=sum((rt(a*c)+PH-1)//PH for _,a,c,_,_ in rows[i:])
        orig=sum((rt(a*c)+PH-1)//PH for _,_,_,a,c in rows[i:])
        print('tail',CUTS[i],'primitive cap',v,'saving',orig-v,
            'fraction global',float(F(v,BUDGET)),'factor box budget',float(v/local_budget))
if __name__=='__main__':main()
