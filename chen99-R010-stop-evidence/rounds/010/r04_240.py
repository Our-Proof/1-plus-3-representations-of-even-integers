"""[240,244] with average W bins and coherent high-2/4 real outer colours."""
from decimal import Decimal as D
from r04 import tune_cuts
from r04_switch import main
from r04_complement import complement,merged_ratio
from r10_inner import ratios

if __name__=='__main__':
    assert max(ratios(11,0,32,merged_colours=True)[1])<D('.17635')
    assert merged_ratio()<D('.224886')
    for s,e,t,conversion,lower,uppers in (
        (240,242,'.419','1.248259305','5.37065031017328',((240,241,'4.116887796227','.00546320'),(241,242,'4.116642765447','.00570823'))),
        (242,244,'.420','1.243358669','5.37067280687029',((242,243,'4.116422431503','.01085170'),(243,244,'4.116131008523','.01114312'))),
    ):
        s,e,t,d=map(D,(s,e,t,'.0045'))
        assert D('.170')*s-8*D(2).ln()>32
        c=complement(s,e,t,merged_colours=True);cc=complement(s,e,t,D(2).ln(),merged_colours=True)
        costs,_,fixed=tune_cuts(s,e,t,('.170','.230'),d,low_scale=D('.17635'),
                               use_sperner=True,middle_bound=c,low_outer_bound=c,mid_abel=True,
                               new_low_lee=True,mask_shell=True,outer_colour=True,high_outer_bound=cc,
                               merged_colours=True,mid_geometry=True,jensen_colours=True,reduce_high2=True)
        assert costs[1:]==(D('.170'),D('.230'))
        switched=main(s,e,t,d,strong_strip=True,average_bins=True)
        assert switched+fixed+costs[0]+D('1e-13')<D(conversion)
        term=s*s*(2*(-D('.093')*s).exp()+(-s/2).exp()+(-D('.674')*s).exp()+(-s).exp())/D('.74')
        assert term<D('40e-6')
        for l,h,ordinary,margin in uppers:
            total=D(conversion)+D(ordinary)+D('40e-6')
            assert D(lower)-total>D(margin)
            print(l,h,switched,costs,fixed,term,total,D(lower)-total,flush=True)
