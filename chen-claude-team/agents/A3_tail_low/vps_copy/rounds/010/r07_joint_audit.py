"""Independent sparse Fourier coefficients and finite hit caps for both coupled pairs."""
from functools import cache
from fractions import Fraction as F
from itertools import combinations
from math import ceil,gcd,isqrt,prod
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'009'))
from r07_spectral_tail import weights,M,B,W,CLASSES,K
L={d:F(v,K) for d,v,*_ in weights()}
DEPTH=json.loads((HERE/'r02_inner.json').read_text())
CFGS=[json.loads(p.read_text()) for p in HERE.glob('r02_factor_cap*.json')]

@cache
def factors(t):
    v=t;fs=[]
    for p in range(17,min(5000,isqrt(t))+1,2):
        if v%p==0:
            fs.append(p);v//=p
            assert v%p
        if p*p>v:break
    if v>1:fs.append(v)
    assert prod(fs)==t and all(p<=5000 for p in fs)
    return fs

@cache
def cap(t):
    fs=factors(t)
    terms=[]
    plain=min(M,CLASSES*(-(-B//(W*t))))
    for row in DEPTH:
        g=row['G_lo']-sum(row['G_remove_hi'][str(p)] for p in fs)
        if g<=0:continue
        c=row['C_hi']-max((row['C_remove_lo'][str(p)] for p in fs),default=0)
        # Each candidate splits into A/H and its fixed rounding remainder; use exact integers.
        a=CLASSES*B*row['scale'];b=W*t*g
        err=-(-15*c*c//(g*g))
        plain=min(plain,-(-a//b)+err)
        terms.append((a,b,15*c*c,g*g))
    local=[]
    for cfg in CFGS:
        j,q=cfg['J'],cfg['Q']
        tot=-(-B*cfg['recips']//(t*q))+cfg['repeats']
        for mass,count in cfg['bins'].values():
            # Round n*15*c^2/g^2 only after multiplication, as the per-bin upper permits.
            best=plain*count
            for a,b,num,den in terms:
                val=-(-a*mass//(b*q))-(-num*count//den)
                best=min(best,val)
            tot+=best
        local.append(-(-tot//j))
    return min(plain,*local)

def gamma(h):
    fs=factors(h)
    a=max(fs);v=h//a
    assert a>20000//17 and v>1
    return 2*L[a]/a*sum(w/d for d,w in L.items() if d%v==0)
def scalar(p,a,g):
    u=cap(p*a)
    return g*((1-F(1,(p-1)*(a-1)))*M+(p*a-a-p)*u)

def audit():
    first=json.loads((HERE/'r02_joint.json').read_text())
    p,a,b=first['pab'];gs=[gamma(p*a),gamma(p*b)]
    assert gs==[F(s) for s in first['gamma']]
    for h,std in zip((p*a,p*b,p*a*b),first['cells']+[first['triple_cap']]):
        assert cap(h)<=std
    G=sum(gs);u,v=first['cells'];z=first['triple_cap']
    solo=[g*(M*(1-F(1,(p-1)*(s-1)))+(p*s-p-s)*ub) for s,g,ub in zip((a,b),gs,(u,v))]
    full=sum(solo)-p*((G-gs[0])*u+(G-gs[1])*v-G*z)
    assert ceil(full)==first['joint_cost']
    assert sum(map(ceil,solo))-ceil(full)==first['integer_saving']
    assert all(s-max(g*M*F(p,p-1),g*M*F(r,r-1))>sum(solo)-full for s,g,r in zip(solo,gs,(a,b)))
    second=json.loads((HERE/'r02_adjacent.json').read_text())
    groups=second['primes'];gs=[-gamma(prod(f)) for f in groups];G=sum(gs)
    assert gs==[F(s) for s in second['g']]
    for h,v in second['caps'].items():assert cap(int(h))<=v
    p=groups[0][0]
    assert groups[1][0]==p
    def uc(t):return second['caps'].get(str(t),cap(t))
    solo=[];fold=[]
    for group,g in zip(groups,gs):
        ph=prod(r-1 for r in group)
        pairs=list(combinations(group,2))
        solo.append(g*(M*(1+F(1,ph))+sum((a*b-a-b)*uc(a*b) for a,b in pairs)))
        fold.append(max([g*M*F(a,a-1) for a in group]+[scalar(a,b,g) for a,b in pairs]))
    aa,bb=[group[1:] for group in groups]
    refund=p*(gs[1]*sum(uc(p*a) for a in aa)+gs[0]*sum(uc(p*b) for b in bb)-G*sum(uc(p*a*b) for a in aa for b in bb))
    assert ceil(sum(solo)-refund)<=second['joint']
    assert all(s-f>refund for s,f in zip(solo,fold))
    print('pair charges',ceil(full),ceil(sum(solo)-refund),'savings',first['integer_saving'],second['save_int'])
if __name__=='__main__':audit()
