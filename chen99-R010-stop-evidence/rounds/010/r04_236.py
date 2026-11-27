"""[236,240] with checked wider middle bins; one box uses b=.330 and the k/3 recovery."""
from decimal import Decimal as D
from r04 import tune_cuts
from r04_switch import main
from r04_complement import complement,merged_ratio
from r10_inner import ratios

if __name__=='__main__':
    assert max(ratios(11,0,32,merged_colours=True)[1])<D('.17635')
    assert merged_ratio()<D('.224886')
    for s,e,t,b,ratio,conversion,terminal,lower,uppers in (
        (236,238,'.418','.330',3,'1.183410968','60e-6','5.37060260143495',((236,237,'4.183953979775','.00317765'),(237,238,'4.183674783621','.00345684'))),
        (238,240,'.420','.326',8,'1.251898255','50e-6','5.37062625627349',((238,239,'4.116114415779','.00256358'),(239,240,'4.115897919459','.00278008'))),
    ):
        s,e,t,d,b=map(D,(s,e,t,'.008',b))
        a=D('.093')
        assert D('.170')*s-8*D(2).ln()>32
        c=complement(s,e,t,merged_colours=True);cc=complement(s,e,t,D(2).ln(),merged_colours=True)
        costs,_,fixed=tune_cuts(s,e,t,('.170','.230'),d,low_scale=D('.17635'),
                               use_sperner=True,middle_bound=c,low_outer_bound=c,mid_abel=True,
                               new_low_lee=True,mask_shell=True,outer_colour=True,high_outer_bound=cc,
                               merged_colours=True,mid_geometry=True,jensen_colours=True,reduce_high2=True,b=b)
        assert costs[1:]==(D('.170'),D('.230'))
        switched=main(s,e,t,d,b=b,strong_strip=True,average_bins=True,strip_ratio=ratio)
        assert switched+fixed+costs[0]+D('1e-13')<D(conversion)
        term=s*s*(2*(-a*s).exp()+(-s/2).exp()+(-(1-b)*s).exp()+(-s).exp())/D('.74')
        assert term<D(terminal)
        for l,h,ordinary,margin in uppers:
            total=D(conversion)+D(ordinary)+D(terminal)
            assert D(lower)-total>D(margin)
            print(l,h,b,switched,costs,fixed,term,total,D(lower)-total,flush=True)
