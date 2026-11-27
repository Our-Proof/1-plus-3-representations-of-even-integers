"""Full conditional exterior bills: [254,256] and two subboxes of [256,258]."""
from decimal import Decimal as D
from r04 import tune_cuts
from r04_switch import main
from r04_complement import complement
from r10_inner import ratios
from r10_outer import ratio_above

if __name__=='__main__':
    for low,high,level,conversion,terminal,lower,uppers in (
        (254,256,'.423','1.242524682','12e-6','5.37074108558088',((254,256,'4.126814538597','.00138986'),)),
        (256,258,'.424','1.237728694','10e-6','5.37061195683836',((256,257,'4.129737332633','.00313593'),(257,258,'4.129159275515','.00371398'))),
    ):
        s,e,t,d=map(D,(low,high,level,'.005'))
        c=complement(s,e,t); cc=complement(s,e,t,D(2).ln())
        assert D('.165')*s-8*D(2).ln()>32
        assert max(ratios(11,0,32)[1])<D('.22475')
        assert max(ratio_above(29,D(40),D('2.57')))<D('.30453')
        costs,_,fixed=tune_cuts(s,e,t,('.165','.240'),d,low_scale=D('.22475'),
                               use_sperner=True,middle_bound=c,low_outer_bound=c,mid_abel=True,
                               new_low_lee=True,mask_shell=True,outer_colour=True,high_outer_bound=cc)
        assert costs[1:]==(D('.170'),D('.230'))
        switched=main(s,e,t,d)
        assert switched+fixed+costs[0]+D('1e-13')<D(conversion)
        term=s*s*(2*(-D('.093')*s).exp()+(-s/2).exp()+(-D('.674')*s).exp()+(-s).exp())/D('.74')
        assert term<D(terminal)
        for l,h,ordinary,margin in uppers:
            total=D(conversion)+D(ordinary)+D(terminal)
            assert D(lower)-total>D(margin)
            print(l,h,switched,costs,fixed,term,total,D(lower)-total,flush=True)
