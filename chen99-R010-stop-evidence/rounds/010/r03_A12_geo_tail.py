"""Simultaneous high-conductor phase kernel on several disjoint real rectangles.
Proof arithmetic is integer/rational. Geometry screening was separate.
"""
from math import gcd,prod,factorial
from itertools import combinations
from bisect import bisect_right
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter
from r03_A12_tail_kernel import PS,W,PH,terms,kcap,rt
from r03_A12_centered import WPS,WI,complement,signed_min
from r03_A3_smallmod import pi_ap_bounds,li_prefix_upper
from r03_directional import small_primes,H,logb,sqrt_hi,ceilq,floorq
M=10002964480772881
BUDGET=307712991850137
CUTS=(15000000,20000000,25000001)
MOD=W//3;UNIT=[t for t in range(MOD) if gcd(t,MOD)==1]
P=small_primes(500000)
HP=[(p*q,(p-1)*(q-1),bisect_right(CUTS,p*q)-1) for p,q in combinations(PS,2)
    if p*q>=CUTS[0]]
assert len(HP)==16446

# Boxes (a lower/upper,b lower/upper,c lower/upper). C upper default full.
def box(name,a,b,c=None):
    al,ah=a;bl,bh=b
    cl,ch=c if c else (bh,(H-5001)//(ah*bh))
    assert 5000<=al<ah<=bl<bh<=cl<ch and ah*bh*ch<=H-5001
    return (name,al,ah,bl,bh,cl,ch)

B0=box('R',(5000,15000),(15000,30000))
B1=box('Rp',(5000,30000),(30000,50000))
B2=box('R3a',(5000,15000),(100000,250000))
B3=box('R3b',(5000,15000),(250000,500000))
B4=box('R3wide',(5000,15000),(100000,500000))
B5=box('R3upper',(5000,15000),(100000,250000),(B4[-1],B2[-1]))
BOXES=(B0,B1,B2,B3,B4,B5)

@lru_cache(None)
def S(l,u):return P[bisect_right(P,l):bisect_right(P,u)]

@lru_cache(None)
def hist(al,ah,bl,bh):
    a=S(al,ah);b=S(bl,bh);NA=len(a)*len(b)
    if (al,ah,bl,bh)==B4[1:5]:
        x=hist(*B2[1:5]);y=hist(*B3[1:5])
        out=[u+v for u,v in zip(x[0],y[0])]
    else:
        ca=Counter(p%W for p in a);cb=Counter(p%W for p in b)
        out=[0]*W
        for x,nx in ca.items():
            for y,ny in cb.items():out[x*y%W]+=nx*ny
    assert sum(out)==NA and all(not x or gcd(i,W)==1 for i,x in enumerate(out))
    return out,NA,a[-1]*b[-1]-a[0]*b[0],len(a),len(b)

@lru_cache(None)
def li_int_up(l,u,n=6):
    L0,L1=logb(l);U0,U1=logb(u)
    return sum(factorial(j-1)*(F(u)/U0**j-F(l)/L1**j) for j in range(1,n+1)) + factorial(n)*(u-l)/L0**(n+1)

@lru_cache(None)
def e_pi(x):return F('2.734')*sqrt_hi(x)/logb(x)[0]

@lru_cache(None)
def caps(q,ps,l,u):
    lo,hi,L,_=pi_ap_bounds(q,ps,l,u)
    phi=prod(p-1 for p in ps)
    ap_hi=floorq(li_int_up(l,u)/phi+e_pi(l)+e_pi(u))
    hi=min(hi,ap_hi)
    U=floorq(li_int_up(l,u)+e_pi(l)+e_pi(u))
    if l<=P[-1]:
        pi_l=bisect_right(P,l)+1
        U=min(U,floorq(li_prefix_upper(u)+e_pi(u))-pi_l)
    assert 0<=lo<=hi and L<=phi*hi and U>=phi*lo and L<=U
    return lo,hi,L,U

def needed():
    v=set()
    for name,al,ah,bl,bh,l,u in BOXES:
        a=S(al,ah);b=S(bl,bh)
        LA=a[-1]*b[-1]-a[0]*b[0];LC=u-l-1
        for h,_,_ in HP:
            for Z in (LA,LC):v.add((Z//h+6)//6)
    return sorted(v)

def phase_weights(ms):
    mx=max(ms);kn=[sum(c for d,c in terms if (6*j)%d==0) for j in range(-mx,mx+1)]
    out={m:[] for m in ms}
    for t in UNIT:
        pref=[0]
        for j,k in zip(range(-mx,mx+1),kn):
            pref.append(pref[-1]+(k if gcd(t+j,MOD)==1 else 0))
        for m in ms:
            w=max(pref[mx-a+m]-pref[mx-a] for a in range(m))
            out[m].append(w)
    return out

def evaluate(BX,ww,override=None):
    name,al,ah,bl,bh,l,u=BX
    raw,NA,LA,na,nb=override if override is not None else hist(al,ah,bl,bh);LC=u-l-1
    # Exact all-W raw histogram, wheel population by complement transform.
    vv=[0]*PH
    for w,cnt in enumerate(raw):
        if cnt:vv[WI[w]]=cnt
    g=complement(vv);assert sum(g)==NA*1485
    lo,hi,L,U=caps(W,WPS,l,u)
    ML=signed_min(g,lo,hi,L,U);MU=-signed_min([-x for x in g],lo,hi,L,U)
    # Actual phase population modulo W/3.
    r=[0]*MOD
    for w,x in enumerate(raw):r[w%MOD]+=x
    cnt=sorted(r[t] for t in UNIT);assert sum(cnt)==NA
    lo,hi,CLO,NC=caps(MOD,(5,7,11,13),l,u)
    # Same ordinary c total; either AP total lower can safely improve it.
    CLO=max(CLO,L);NC=min(NC,U)
    aa={};cc={}
    for h,phi,_ in HP:
        ma=(LA//h+6)//6;mc=(LC//h+6)//6
        if ma not in aa:aa[ma]=sum(x*y for x,y in zip(cnt,sorted(ww[ma])))
        if mc not in cc:cc[mc]=-signed_min([-w for w in ww[mc]],lo,hi,CLO,NC)
    rows=[[0,0,0] for _ in range(len(CUTS)-1)]
    for h,phi,i in HP:
        a0=LA//h+1;c0=LC//h+1;ma=(a0+5)//6;mc=(c0+5)//6
        a=min(NA*kcap(a0),aa[ma])-(1485*NA*NA)//phi
        c=min(NC*kcap(c0),cc[mc])-(1485*CLO*CLO)//phi
        assert a>=0 and c>=0
        rows[i][0]+=1;rows[i][1]+=a;rows[i][2]+=c
    caps_tail=[(rt(a*c)+PH-1)//PH for _,a,c in rows]
    total=sum(caps_tail);quota=F(BUDGET*ML,M)
    print('box',name,BX[1:], 'A,B,AB',na,nb,NA,'C bounds',CLO,NC,
          'AB/C diameters',LA,LC,flush=True)
    print('box',name,'M_R',ML,MU,'AP5005 per-class',lo,hi,'AB phases',min(cnt),max(cnt),
          '>=15m',total,'>=20m',caps_tail[-1],'quota',floorq(quota),
          'ratio',float(total/quota),flush=True)
    return ML,MU,total,caps_tail[-1]

def main():
    ms=needed();print('phase length count and max',len(ms),max(ms),flush=True)
    ww=phase_weights(ms);print('phase table ready',flush=True)
    result={}
    for b in BOXES:result[b[0]]=evaluate(b,ww)
    groups=(('R','Rp'),('R','Rp','R3a'),('R','Rp','R3a','R3b'),('R','Rp','R3wide','R3upper'))
    for group in groups:
        a,b,c,d=[sum(result[k][i] for k in group) for i in range(4)]
        Q=F(BUDGET*a,M)
        print('group',group,'M_R sum',a,b,'cap 15m/20m',c,d,'quota',floorq(Q),
              'reserve',floorq(Q)-c,'ratio',float(c/Q),flush=True)

if __name__=='__main__':main()
