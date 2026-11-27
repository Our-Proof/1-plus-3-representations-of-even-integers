"""Uniform counts in every even residue modulo 30030, for any h in the window."""
from fractions import Fraction as F
from math import isqrt, gcd, ceil
from pathlib import Path
import sys, json

HERE=Path(__file__).resolve().parent
W=30030
T=10**10
L1=4697471219633464
M1=10229622480749400


def ratios():
    param=json.loads((HERE/'r02_zlower.json').read_text())
    idx=param['z'].index(5000)
    result=[]
    for row in (HERE/'r05_uniform_s5000.tsv').read_text().splitlines():
        d,_,triples=map(int,row.split())
        four=392327720112400 if d==1 else 1190700853367027
        m=triples+four+13515783
        l=int(param['masks'][str(d)][idx])
        result.append((d,F(m,l)))
    assert max(v for _,v in result)==F(M1,L1)
    return result


def reflected_ratio():
    profile=json.loads((HERE/'r02_zlower.json').read_text())
    idx=profile['z'].index(5000)
    rows=[list(map(int,s.split())) for s in (HERE/'r05_cell_reflect.tsv').read_text().splitlines()]
    loss={d:F(n,k) for d,n,k in rows}
    answer=max(ratio-loss[d]/int(profile['masks'][str(d)][idx]) for d,ratio in ratios())
    assert answer==F(160147017318161405,75159539514135424)
    return answer


def sieve_bounds(radii):
    top=max(radii)
    phi=list(range(top+1))
    supported=[gcd(d,W)==1 for d in range(top+1)]
    for p in range(2,top+1):
        if phi[p]!=p: continue
        for d in range(p,top+1,p): phi[d]-=phi[d]//p
        for d in range(p*p,top+1,p*p): supported[d]=False
    denlow=[0]*(top+1)
    denhi=[0]*(top+1)
    for d in range(1,top+1):
        denlow[d]=denlow[d-1]+(T//phi[d] if supported[d] else 0)
        denhi[d]=denhi[d-1]+((T+phi[d]-1)//phi[d] if supported[d] else 0)
    result=[]
    for r in radii:
        # lambda_d=mu(d)*d/phi(d)*G_d(R/d)/G(R).
        # Round just the numerator sum outward in units 1/T.
        num=sum((d*denhi[r//d]+phi[d]-1)//phi[d] for d in range(1,r+1) if supported[d])
        g=F(denlow[r],T)
        ell=F(num,denlow[r])
        result.append((r,g,ell))
    return result


def per_m(h,coeff):
    j=(h+W-1)//W
    cap=ceil(F(25*h,1071*5760))+15220000000
    mode='GM'
    for r,g,ell in coeff:
        # The AP contains at most ceil(R/30030) possible positive p<=R.
        sel=F(j,1)/g+ell**2+(r+W-1)//W
        v=int(sel)
        if v<cap: cap,mode=v,r
    return cap,mode


def good(h,coeff):
    v,mode=per_m(h,coeff)
    return max(0,h//W-M1*v//L1),mode,v


if __name__=='__main__':
    ratios()
    radii=[3000,4000,5000,6000,8000,10000,12500,15000,20000,30000,50000,75000,100000,150000,250000]
    coeff=sieve_bounds(radii)
    for h in [10**16,10**15,10**14,10**13,10**12,7*10**11,5*10**11,3*10**11,2*10**11,10**11,5*10**10]:
        print(h,*good(h,coeff))
    # Determine a universal one-point length even under a worst lattice residue.
    # Requiring an integer number of full W periods makes the bound monotone
    # for each fixed radius with 1-M1/(L1*G)>0.
    lo,hi=1,10**12
    while hi-lo>1:
        mid=(hi+lo)//2
        if good(mid*W,coeff)[0]>0: hi=mid
        else:lo=mid
    print('smallest certified full-period multiple (this grid)',W*hi,good(W*hi,coeff))
