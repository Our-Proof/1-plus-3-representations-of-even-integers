"""[228,230], per-layer cuts and the lower real-inner-wheel factor."""
from decimal import Decimal as D
from r04_layercuts import total as layer_total
from r04_switch import main
from r04_complement import merged_ratio
from r10_inner import ratios

if __name__=='__main__':
    assert max(ratios(11,0,30,merged_colours=True)[1])<D('.17717')
    assert merged_ratio()<D('.224886')
    s,e,t,d,b=map(D,(228,230,'.418','.009','.3332'))
    pairs=[('.165','.215'),('.165','.220'),('.170','.225'),('.170','.230'),('.175','.230'),('.175','.235'),('.180','.240'),('.180','.245')]
    rect,adj,fixed,used=layer_total(s,e,t,d,b,pairs=pairs,adaptive_layers=True,low_scale='.17717',low_floor=30)
    switched=main(s,e,t,d,b=b,strong_strip=True,average_bins=True,variable_strip=True,strong_first=True)
    assert switched+rect+D('1e-13')<D('1.133886098')
    print('layer cuts',used,flush=True)
    term=s*s*(2*(-D('.093')*s).exp()+(-s/2).exp()+(-(1-b)*s).exp()+(-s).exp())/D('.74')
    assert term<D('120e-6')
    for l,h,ordinary,margin in ((228,229,'4.233513233121','.00295637'),(229,230,'4.233123039543','.00334656')):
        total=D('1.133886098')+D(ordinary)+D('120e-6')
        assert D('5.37047570174623')-total>D(margin)
        print(l,h,switched,adj,fixed,term,total,D('5.37047570174623')-total,flush=True)
