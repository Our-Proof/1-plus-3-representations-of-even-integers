"""Use actual AB wheel populations and rigorous C AP populations in exact window."""
from math import gcd
from itertools import combinations
from bisect import bisect_right
from fractions import Fraction as F
from r03_A12_tail_kernel import A,B,K,X,NA,NC,LA,LC,PS,PH,W,terms,kcap,rt
from r03_A12_tail_primitive import CLO,ML,M,BUDGET
from r03_A3_smallmod import pi_ap_bounds
from r03_A12_centered import signed_min
CUTS=[10000000,15000000,20000000,25000001]
JMAX=(LC//CUTS[0]+6)//6+1
MOD=W//3;UNIT=[t for t in range(MOD) if gcd(t,MOD)==1]
KN=[sum(c for d,c in terms if (6*j)%d==0) for j in range(-JMAX,JMAX+1)]
phaseweights=[[] for _ in range(JMAX+1)]
for t in UNIT:
    pref=[0]
    for j,k in zip(range(-JMAX,JMAX+1),KN):
        pref.append(pref[-1]+(k if gcd(t+j,MOD)==1 else 0))
    for m in range(1,JMAX+1):
        v=max(pref[JMAX-a+m]-pref[JMAX-a] for a in range(m))
        phaseweights[m].append(v)
# Exact CRT wheel population of U=AB; product uniqueness proved.
raw=[0]*MOD
for a in A:
    for b in B:raw[a*b%MOD]+=1
counts=sorted(raw[t] for t in UNIT)
assert sum(counts)==NA and min(counts)>0
lo,hi,L,_=pi_ap_bounds(MOD,(5,7,11,13),K,X)
print('AB unit count min/max',min(counts),max(counts),'C AP per-class',lo,hi,'C total',L,NC,flush=True)
ab=[0]*(JMAX+1);c=[0]*(JMAX+1)
mx=[0]*(JMAX+1)
for m in range(1,JMAX+1):
    weights=phaseweights[m]
    mx[m]=max(weights)
    # Rearrangement upper for any multiplicative h permutation of unit phases.
    ab[m]=sum(a*b for a,b in zip(counts,sorted(weights)))
    # Actual c count in the permuted unit phase class obeys exact same AP caps.
    c[m]=-signed_min([-w for w in weights],lo,hi,L,NC)
    assert ab[m]<=NA*mx[m] and c[m]<=NC*mx[m]

def cap(h):
    na=LA//h+1;nc=LC//h+1
    ma=(na+5)//6;mc=(nc+5)//6
    ba= min(NA*kcap(na),ab[ma]);bc=min(NC*kcap(nc),c[mc])
    oa= min(NA*kcap(na),NA*mx[ma]);oc=min(NC*kcap(nc),NC*mx[mc])
    return ba,bc,oa,oc

def main():
    rows=[[0]*5 for _ in range(len(CUTS)-1)]
    for p,q in combinations(PS,2):
        h=p*q;i=bisect_right(CUTS,h)-1
        if i<0 or i>=len(rows):continue
        phi=(p-1)*(q-1);ba,bc,oa,oc=cap(h)
        ap=1485*NA*NA//phi;cp=1485*CLO*CLO//phi
        a=ba-ap;c=bc-cp;ao=oa-ap;co=oc-cp
        assert 0<=a<=ao and 0<=c<=co
        row=rows[i];row[0]+=1;row[1]+=a;row[2]+=c;row[3]+=ao;row[4]+=co
    local=F(BUDGET*ML,M)
    for i,(n,a,c,ao,co) in enumerate(rows):
        v=(rt(a*c)+PH-1)//PH;orig=(rt(ao*co)+PH-1)//PH
        print('band',CUTS[i],CUTS[i+1],n,'phase bound',v,'exact max old',orig,'saving',orig-v)
    for i in range(len(rows)):
        v=sum((rt(a*c)+PH-1)//PH for _,a,c,_,_ in rows[i:])
        orig=sum((rt(a*c)+PH-1)//PH for _,_,_,a,c in rows[i:])
        print('tail',CUTS[i],'phase bound',v,'exact max old',orig,'saving',orig-v,'box budget factor',float(v/local))
if __name__=='__main__':main()
