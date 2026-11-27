"""Linear-time bound for a star with all prime leaves above R/17, omitting prepaid modes."""
from fractions import Fraction as F
from math import ceil,isqrt,prod
from r07_joint_audit import M,B,W,CLASSES,L,CFGS,cap,gamma,factors
from r02_band_check import quadratic,T

def simultaneous(cross_weight,npairs,p,smallest):
    # Sum B/(p*a_i*a_j) once; every inner support modulus is smaller than any leaf.
    ds=[(1,1,1)]
    for d in L:
        if d>smallest-1:break
        if d==1 or d%p==0:continue
        fs=factors(d)
        ph=prod(r-1 for r in fs)
        sigma=prod(r+1 for r in fs)
        ds.append((d,ph,sigma))
    limits=(1,23,37,59,89,127,191,283,409,599,839,smallest-1)
    options=[]
    for limit in limits:
        G=sum(F(1,ph) for d,ph,_ in ds if d<=limit)
        C=sum(F(sigma,ph) for d,ph,sigma in ds if d<=limit)
        options.append((CLASSES*cross_weight/(W*G),15*npairs*(C/G)**2))
    direct=min(ceil(a+b) for a,b in options)
    weighted=[]
    for cfg in CFGS:
        q=cfg['Q']
        tot=cross_weight*cfg['recips']/q+npairs*cfg['repeats']
        for mass,count in cfg['bins'].values():
            tot+=min(a*mass/q+b*count for a,b in options)
        weighted.append(ceil(tot/cfg['J']))
    return min(direct,*weighted)

def main():
    p=239;R=20000
    leaves=[a for a in range(R//17+1,5001) if all(a%q for q in range(2,isqrt(a)+1))
            and not 1000001<=p*a<=1010000]
    # Since the center and all leaves are pairwise distinct and auxiliary,
    # each CRT cell has at most 1485 * (B/(30030*p*a*b) + 1) integers.
    # Use a fixed-scale upper for each reciprocal and square the sum exactly.
    u=10**14
    z=[-(-u//a) for a in leaves]
    pairs=len(z)*(len(z)-1)//2
    e2num=(sum(z)**2-sum(t*t for t in z))//2
    cross=ceil(F(CLASSES*B*e2num,W*p*u*u))+CLASSES*pairs
    plain_cross=cross
    cross=min(cross,simultaneous(F(B*e2num,p*u*u),pairs,p,min(leaves)))
    g={a:gamma(p*a) for a in leaves};G=sum(g.values())
    assert min(g.values())>0
    lo0,hi0=quadratic(1);lop,hip=quadratic(p)
    raw_lo=F(lo0-hip,T*T);raw_hi=F(hi0-lop,T*T)
    assert raw_hi<0
    gp=G-raw_hi
    prime_pay=-raw_lo*p*M/(p-1)
    baseline=prime_pay
    solo=ceil(prime_pay)
    upper=prime_pay+gp*p*cross
    folded=0;flips=0
    for a,v in g.items():
        old=v*(1-F(1,(p-1)*(a-1)))*M
        cell=cap(p*a)
        price=old+v*(p*a-p-a)*cell
        baseline+=price;solo+=ceil(price)
        now=old+max(F(0),v*(p-1)*a-gp*p)*cell
        alt=v*M*F(p,p-1)
        flips+=int(now<alt)
        upper+=max(now,alt)
        folded+=v*M*F(a,a-1)
    joint=ceil(max(upper,folded))
    print('p, leaves, first and last, collision pairs',p,len(leaves),leaves[0],leaves[-1],pairs)
    print('plain and three-factor intersection sums',plain_cross,cross)
    print('baseline, joint, refund, adverse folded leaves',solo,joint,solo-joint,flips)
    print('previous five-band remainder, current',25028276701242,25028276701242-joint)
if __name__=='__main__':main()
