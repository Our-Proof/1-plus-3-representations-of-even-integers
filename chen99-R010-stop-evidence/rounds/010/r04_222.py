"""[222,223], complete grouped (3,5)-mask conductor sieve."""
from decimal import Decimal as D
from r04_layercuts import total as layer_total
from r04_switch import main
from r04_425 import colour_moment_factors
from r04_complement import merged_ratio
from r10_inner import ratios

if __name__=='__main__':
    assert max(ratios(11,0,30,merged_colours=True)[1])<D('.17717')
    assert merged_ratio()<D('.224886') and merged_ratio((3,5))<D('.072731')
    assert colour_moment_factors()==tuple(map(D,('.19041','.2912','.64562','1')))
    s,e,t,d,b=map(D,(222,223,'.419','.008','.3332'))
    pairs=[('.162','.215'),('.170','.225'),('.170','.230'),('.175','.235'),('.177','.240'),('.180','.245'),('.182','.250'),('.185','.260'),('.185','.265')]
    rect,adj,fixed,used=layer_total(s,e,t,d,b,pairs=pairs,adaptive_layers=True,low_scale='.17717',low_floor=30,wheel_moments=True,dynamic_fifth=True,layer_lee=True,weighted_lee=True,tight_risk=True,split_middle=True,split_primes=(3,),grouped_middle=True,group_pairs=((3,5),))
    switched=main(s,e,t,d,b=b,strong_strip=True,average_bins=True,variable_strip=True,strong_first=True,local_main_moment=True)
    assert switched+rect+D('1e-13')<D('1.136302206')
    term=s*s*(2*(-D('.093')*s).exp()+(-s/2).exp()+(-(1-b)*s).exp()+(-s).exp())/D('.74')
    assert term<D('180e-6')
    total=D('1.136302206')+D('4.232787750863')+D('180e-6')
    assert D('5.37035349496291')-total>D('.00108353')
    print('layer cuts',used,flush=True)
    print(switched,adj,fixed,term,total,D('5.37035349496291')-total,flush=True)
