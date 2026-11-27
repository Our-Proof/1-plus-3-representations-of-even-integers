"""Two-radius Selberg square: exact main orthogonality, three complete error bills."""
from decimal import Decimal as D
from r04_layercuts import total as layer_total
from r04_switch import main

DEFAULT_PAIRS=[('.162','.215'),('.170','.225'),('.170','.230'),('.175','.235'),('.177','.240'),('.180','.245'),('.182','.250'),('.185','.260'),('.185','.265')]


def parts(s,e,t,width,b='.3332',pairs=DEFAULT_PAIRS):
    r,adj,fixed,used=layer_total(s,e,t,width,b,pairs=pairs,adaptive_layers=True,low_scale='.17717',low_floor=30,wheel_moments=True,dynamic_fifth=True,layer_lee=True,weighted_lee=True,tight_risk=True,split_middle=True,split_primes=(3,),grouped_middle=True,group_pairs=((3,5),))
    m=main(s,e,t,width,b=b,strong_strip=True,average_bins=True,variable_strip=True,strong_first=True,local_main_moment=True)
    return m,r


def mix_from_parts(t_hi,t_lo,high,mid,low):
    t_hi,t_lo=map(D,(t_hi,t_lo));mh,eh=map(D,high);mc,ec=map(D,mid);ml,el=map(D,low)
    assert 0<t_lo<t_hi<D('.5')
    factor=(t_hi+t_lo)**2/(4*t_hi*t_lo)+D('1e-30')
    def price(eps):
        return (1-eps*eps)*mh+eps*eps*ml+(1-eps)**2*eh+2*eps*(1-eps)*factor*ec+eps*eps*el
    # Choose a rational mixing coefficient; every candidate is feasible.
    eps=min((D(i)/1000 for i in range(1001)),key=price)
    return price(eps)+D('1e-12'),eps,factor


def total(s,e,t_hi,t_lo,width,b='.3332',pairs=DEFAULT_PAIRS,high=None):
    s,e,t_hi,t_lo,width,b=map(D,(s,e,t_hi,t_lo,width,b))
    assert t_hi/2<b and t_lo/2<b
    t_mid=(t_hi+t_lo)/2
    vals=[]
    for t,known in ((t_hi,high),(t_mid,None),(t_lo,None)):
        v=parts(s,e,t,width,b,pairs) if known is None else tuple(map(D,known))
        vals.append(v)
        print('component',s,e,t,*v,flush=True)
    value,eps,factor=mix_from_parts(t_hi,t_lo,*vals)
    return value,eps,factor,vals

if __name__=='__main__':
    from sys import argv
    print(total(*argv[1:]),flush=True)
