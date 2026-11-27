"""Full conditioned positive balance on the four consecutive conversion boxes 246--254."""
from decimal import Decimal as D
from r04 import tune_cuts
from r04_switch import main
from r04_complement import complement,merged_ratio
from r10_inner import ratios
from r10_outer import ratio_above

if __name__=='__main__':
    rows=(
        (246,248,'.422','.0045',True,True,'1.245799072','25e-6','5.37069636073453',((246,247,'4.122024370564','.00284791'),(247,248,'4.121657921603','.00321436'))),
        (248,250,'.423','.0045',True,True,'1.241091432','25e-6','5.37071404109684',((248,249,'4.121368757381','.00822885'),(249,250,'4.120938733563','.00865887'))),
        (250,252,'.423','.0045',True,False,'1.240428011','20e-6','5.37046116976849',((250,252,'4.128508750505','.00150440'),)),
        (252,254,'.422','.005',False,False,'1.247594833','15e-6','5.37046116976849',((252,253,'4.119667355177','.00318398'),(253,254,'4.119099064060','.00375227'))),
    )
    assert merged_ratio()<D('.224886')
    assert max(ratios(11,0,32,merged_colours=True)[1])<D('.17635')
    assert max(ratios(11,0,32)[1])<D('.22475')
    assert max(ratio_above(29,D(40),D('2.57')))<D('.30453')
    for low,high,level,width,merged,geometry,conversion,terminal,lower,uppers in rows:
        s,e,t,d=map(D,(low,high,level,width))
        c=complement(s,e,t,merged_colours=merged); cc=complement(s,e,t,D(2).ln())
        assert D('.170')*s-8*D(2).ln()>32
        costs,_,fixed=tune_cuts(s,e,t,('.170','.230'),d,low_scale=D('.17635' if merged else '.22475'),
                               use_sperner=True,middle_bound=c,low_outer_bound=c,mid_abel=True,
                               new_low_lee=True,mask_shell=True,outer_colour=True,high_outer_bound=cc,
                               merged_colours=merged,mid_geometry=geometry,jensen_colours=geometry)
        assert costs[1:]==(D('.170'),D('.230'))
        switched=main(s,e,t,d,strong_strip=geometry)
        assert switched+fixed+costs[0]+D('1e-13')<D(conversion)
        term=s*s*(2*(-D('.093')*s).exp()+(-s/2).exp()+(-D('.674')*s).exp()+(-s).exp())/D('.74')
        assert term<D(terminal)
        for l,h,ordinary,margin in uppers:
            total=D(conversion)+D(ordinary)+D(terminal)
            assert D(lower)-total>D(margin)
            print(l,h,switched,costs,fixed,term,total,D(lower)-total,flush=True)
