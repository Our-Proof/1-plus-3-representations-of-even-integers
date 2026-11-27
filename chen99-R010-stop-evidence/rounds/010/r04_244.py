"""[244,246] with the independently verified mixed reciprocal-prime guard."""
from decimal import Decimal as D
from r04 import tune_cuts
from r04_switch import main
from r04_complement import complement,merged_ratio
from r10_inner import ratios

if __name__=='__main__':
    s,e,t,d=D(244),D(246),D('.421'),D('.0045')
    c=complement(s,e,t,merged_colours=True); cc=complement(s,e,t,D(2).ln())
    assert D('.170')*s-8*D(2).ln()>32
    assert max(ratios(11,0,32,merged_colours=True)[1])<D('.17635')
    assert merged_ratio()<D('.224886')
    costs,_,fixed=tune_cuts(s,e,t,('.170','.230'),d,low_scale=D('.17635'),
                           use_sperner=True,middle_bound=c,low_outer_bound=c,mid_abel=True,
                           new_low_lee=True,mask_shell=True,outer_colour=True,high_outer_bound=cc,
                           merged_colours=True,mid_geometry=True,jensen_colours=True)
    assert costs[1:]==(D('.170'),D('.230'))
    switched=main(s,e,t,d,strong_strip=True)
    assert switched+fixed+costs[0]+D('1e-13')<D('1.250417655')
    term=s*s*(2*(-D('.093')*s).exp()+(-s/2).exp()+(-D('.674')*s).exp()+(-s).exp())/D('.74')
    assert term<D('30e-6')
    for l,h,ordinary,lower,margin in ((244,245,'4.115875896571','5.37078603601051','.00446248'),(245,246,'4.115874879567','5.37083697472792','.00451444')):
        total=D('1.250417655')+D(ordinary)+D('30e-6')
        assert D(lower)-total>D(margin)
        print(l,h,switched,costs,fixed,term,total,D(lower)-total,flush=True)
