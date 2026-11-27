"""[226,228] with higher-colour harmonic wheels and true k0 Lee constants."""
from decimal import Decimal as D
from r04_layercuts import total as layer_total
from r04_switch import main
from r04_complement import merged_ratio
from r04_425 import colour_moment_factors
from r10_inner import ratios

if __name__=='__main__':
    assert max(ratios(11,0,30,merged_colours=True)[1])<D('.17717')
    assert merged_ratio()<D('.224886')
    assert colour_moment_factors()==tuple(map(D,('.19041','.2912','.64562','1')))
    s,e,t,d,b=map(D,(226,228,'.419','.009','.3332'))
    pairs=[('.165','.215'),('.165','.220'),('.170','.225'),('.170','.230'),('.175','.230'),('.175','.235'),('.180','.240'),('.180','.245'),('.180','.250'),('.185','.250'),('.185','.255')]
    rect,adj,fixed,used=layer_total(s,e,t,d,b,pairs=pairs,adaptive_layers=True,low_scale='.17717',low_floor=30,wheel_moments=True,dynamic_fifth=True)
    switched=main(s,e,t,d,b=b,strong_strip=True,average_bins=True,variable_strip=True,strong_first=True)
    assert switched+rect+D('1e-13')<D('1.133000923')
    print('layer cuts',used,flush=True)
    term=s*s*(2*(-D('.093')*s).exp()+(-s/2).exp()+(-(1-b)*s).exp()+(-s).exp())/D('.74')
    assert term<D('140e-6')
    for l,h,ordinary,margin in ((226,227,'4.234223650150','.00307434'),(227,228,'4.233792843957','.00350515')):
        total=D('1.133000923')+D(ordinary)+D('140e-6')
        assert D('5.37043891782882')-total>D(margin)
        print(l,h,switched,adj,fixed,term,total,D('5.37043891782882')-total,flush=True)
