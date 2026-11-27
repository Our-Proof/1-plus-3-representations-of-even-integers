"""[258,261] conversion enclosure, with two complete ordinary upper subboxes."""
from decimal import Decimal as D
from r04 import tune_cuts
from r04_switch import main
from r04_complement import complement
from r10_inner import ratios
from r10_outer import ratio_above

if __name__=='__main__':
    s,e,t,d=D(258),D(261),D('.425'),D('.005')
    c=complement(s,e,t); cc=complement(s,e,t,D(2).ln())
    assert D('.165')*s-8*D(2).ln()>32
    assert max(ratios(11,0,32)[1])<D('.22475')
    assert max(ratio_above(29,D(40),D('2.57')))<D('.30453')
    costs,_,fixed=tune_cuts(s,e,t,('.165','.240'),d,low_scale=D('.22475'),
                           use_sperner=True,middle_bound=c,low_outer_bound=c,mid_abel=True,
                           new_low_lee=True,mask_shell=True,outer_colour=True,high_outer_bound=cc)
    assert costs[1:]==(D('.170'),D('.230'))
    switched=main(s,e,t,d)
    assert switched+fixed+costs[0]+D('1e-13')<D('1.234105908')
    term=s*s*(2*(-D('.093')*s).exp()+(-s/2).exp()+(-D('.674')*s).exp()+(-s).exp())/D('.74')
    assert term<D('8e-6')
    for low,high,ordinary,margin in ((258,260,'4.135310023608','.00108915'),(260,261,'4.127864214127','.00853496')):
        total=D('1.234105908')+D(ordinary)+D('8e-6')
        assert D('5.37051308266703')-total>D(margin)
        print(low,high,switched,costs,fixed,term,total,D('5.37051308266703')-total,flush=True)
