"""Compare 05's positive primitive direct c-axis bound on new real geometries.
No role or AP per high h. Only positive D_h direction (not absolute).
"""
from itertools import combinations
from math import prod
from functools import lru_cache
from bisect import bisect_right
from fractions import Fraction as F
from r03_A12_tail_kernel import PS
M=10002964480772881;BUDGET=307712991850137
# Actual certified data in r03_A12_geo_tail.txt and r03_A12_geo_triangle.txt.
# name: (AB cardinality, C diameter, M_R lower, M_R upper)
BOXES={
'R':(1617735,8888858887,169603020200522,169782089483425),
'Rtri':(2650655,8888858887,277889555726541,278192166861821),
'Rp':(4863488,2666616665,161901442695532,162064225196267),
'R3a':(13510420,1066416665,188207044378533,188302765067327),
'R3b':(21150990,532833332,152536013715730,152607510047554),
'R3wide':(34661410,532833332,249971279234544,250085926838966),
'R3upper':(13510420,533333332,90691530237206,90744615088590)
}
# R05's exact dual 5,7 wheel menu; see r05_medium_direct.py.
base=[(35,0)]*36
for a in combinations(range(5),2):
    for b in combinations(range(7),2):
        x=[0]
        for j in range(70):x.append(x[-1]+(j%5 not in a and j%7 not in b))
        for k in range(36):
            lo=min(x[i+k]-x[i] for i in range(35));hi=max(x[i+k]-x[i] for i in range(35))
            base[k]=(min(base[k][0],lo),max(base[k][1],hi))
assert base[0]==(0,0) and base[35]==(15,15)
menu=[(11,2),(13,2)]+[(p,1) for p in PS if p<=149]
@lru_cache(None)
def cap(n,k=len(menu)):
    if k==0:
        T,r=divmod(n,35);lo,hi=base[r];return 15*T+lo,15*T+hi
    p,e=menu[k-1];lo,hi=cap(n,k-1)
    l,_=cap(n//p,k-1);_,u=cap((n+p-1)//p,k-1)
    return max(0,lo-e*u),min(hi,hi-e*l)
CUTS=[1000000,2000000,5000000,10000000,15000000,20000000,25000001]
HP=[(p*q,(p-1)*(q-1),bisect_right(CUTS,p*q)-1) for p,q in combinations(PS,2) if p*q>=CUTS[0]]
assert min(h for h,_,_ in HP)>149*5000
GROUPS=(('Rtri','Rp'),('Rtri','Rp','R3a'),('Rtri','Rp','R3wide'),
        ('Rtri','Rp','R3a','R3b'),('Rtri','Rp','R3wide','R3upper'))
def main():
    res={}
    for name,(NA,LC,ML,MU) in BOXES.items():
        rows=[[0,0,0] for _ in range(len(CUTS)-1)]
        for h,phi,i in HP:
            n=(LC//h+6)//6
            _,u=cap(n)
            rows[i][0]+=1;rows[i][1]+=NA*u;rows[i][2]+=(MU+phi-1)//phi
        print('box',name,'prefix',rows,flush=True)
        tails=[sum(r[1]+r[2] for r in rows[i:]) for i in range(len(rows))]
        q=F(BUDGET*ML,M);res[name]=tails
        print('box',name,'tail cuts',CUTS[:-1],'direct positive caps',tails,'quota',int(q),
              'ratio15m',float(tails[4]/q),flush=True)
    for g in GROUPS:
        ML=sum(BOXES[k][2] for k in g);MU=sum(BOXES[k][3] for k in g)
        Q=F(BUDGET*ML,M);v=[sum(res[k][i] for k in g) for i in range(len(CUTS)-1)]
        print('group',g,'M range',ML,MU,'quota',int(Q),'tail caps',v,'ratios',
            [float(x/Q) for x in v],flush=True)
def thresholds():
    # Comparison quota only: this leaves effectively no allowance for all
    # the as-yet-unpaid lower h and single-conductor terms.
    for g in (GROUPS[0],GROUPS[1],GROUPS[3]):
        Q=BUDGET*sum(BOXES[k][2] for k in g)//M
        s=0;n=0;last=0
        for h,phi,i in sorted(HP,reverse=True):
            t=sum(NA*cap((LC//h+6)//6)[1]+(MU+phi-1)//phi
                  for NA,LC,ML,MU in (BOXES[k] for k in g))
            if s+t>Q:
                print(g,'smallest included h',last,'excluded nearest',h,
                      'count',n,'cap',s,'quota',Q,'unused',Q-s)
                break
            s+=t;n+=1;last=h
if __name__=='__main__':
    import sys
    thresholds() if '--threshold' in sys.argv else main()
