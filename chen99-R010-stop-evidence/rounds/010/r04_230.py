"""[230,232], a=.093 b=.3332, with per-layer cuts and an adaptive full-weight grid."""
from decimal import Decimal as D
from r04_layercuts import total as layer_total
from r04_switch import main
from r04_complement import merged_ratio
from r10_inner import ratios

if __name__=='__main__':
    assert max(ratios(11,0,32,merged_colours=True)[1])<D('.17635')
    assert merged_ratio()<D('.224886')
    s,e,t,d,b=map(D,(230,232,'.419','.008','.3332'))
    pairs=[('.165','.215'),('.165','.220'),('.170','.225'),('.170','.230'),('.175','.230'),('.175','.235'),('.180','.240'),('.180','.245')]
    rect,adj,fixed,used=layer_total(s,e,t,d,b,pairs=pairs,adaptive_layers=True)
    switched=main(s,e,t,d,b=b,strong_strip=True,average_bins=True,variable_strip=True,strong_first=True)
    assert switched+rect+D('1e-13')<D('1.128198264')
    print('layer cuts',used,flush=True)
    term=s*s*(2*(-D('.093')*s).exp()+(-s/2).exp()+(-(1-b)*s).exp()+(-s).exp())/D('.74')
    assert term<D('100e-6')
    for l,h,ordinary,margin in ((230,231,'4.233263915765','.00894935'),(231,232,'4.232925745310','.00928752')):
        total=D('1.128198264')+D(ordinary)+D('100e-6')
        assert D('5.37051153669337')-total>D(margin)
        print(l,h,switched,adj,fixed,term,total,D('5.37051153669337')-total,flush=True)
