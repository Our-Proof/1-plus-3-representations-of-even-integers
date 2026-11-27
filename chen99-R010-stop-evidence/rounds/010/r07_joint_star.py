"""Polynomial-size common-prime union certificate for a genuine block of semiprime frequencies."""
from fractions import Fraction as F
from itertools import combinations
from math import ceil,isqrt
from r07_joint_audit import M,cap,gamma,scalar

def group(p,leaves,with_prime=False):
    gs={a:gamma(p*a) for a in leaves}
    assert all(v>0 for v in gs.values())
    G=sum(gs.values())
    us={a:cap(p*a) for a in leaves}
    prime_price=0
    extra_G=0
    if with_prime:
        # Inclusion-exclusion of the diagonalized quadratic form gives gamma_p.
        from r02_band_check import quadratic,T
        lo0,hi0=quadratic(1)
        lop,hip=quadratic(p)
        near=F(hi0-lop,T*T)
        far=F(lo0-hip,T*T)
        assert far<=near<0
        extra_G=-near
        prime_price=-far*p*M/(p-1)
        print('negative hub coefficient x 1e24, lower/upper',far*10**24//1,ceil(near*10**24))
    pair_sum=sum(cap(p*a*b) for a,b in combinations(leaves,2))
    solo=[scalar(p,a,gs[a]) for a in leaves]
    res={}
    G+=extra_G
    # k=1 is Bonferroni. Larger k gives another integer-valued polynomial minorant.
    for k in (1,2,3,4):
        A=F(2,k+1);D=F(2,k*(k+1))
        cross=p*G*D*pair_sum
        separated=[];rm=0
        for a,g in gs.items():
            coef=(p-1)*a*g-p*G*A
            if coef<0: x=0
            else:x=coef*us[a]
            unit=g*(1-F(1,(p-1)*(a-1)))*M+x
            folded=g*(1+F(1,p-1))*M
            rm+=int(folded>unit)
            separated.append(max(unit,folded))
        hubfold=sum(g*M*F(a,a-1) for a,g in gs.items())
        res[k]=(ceil(max(hubfold,sum(separated)+cross+prime_price)),rm)
    price,k,rm=min((v[0],k,v[1]) for k,v in res.items())
    print('shared prime, leaves',p,leaves)
    print('separately rounded, once-rounded independent',sum(map(ceil,solo))+ceil(prime_price),ceil(sum(solo)+prime_price))
    print('intersection caps, k/prices',pair_sum,res)
    print('universal joint price, saving, k, worsened leaves',price,sum(map(ceil,solo))+ceil(prime_price)-price,k,rm)
    return price
if __name__=='__main__':
    leaves=[p for p in range(4607,4832) if all(p%v for v in range(2,isqrt(p)+1))]
    group(239,leaves)
    group(239,leaves,True)
