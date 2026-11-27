"""[261,265] conversion enclosure, with two complete ordinary upper subboxes."""
from decimal import Decimal as D
from r04 import tune_cuts
from r04_switch import main
from r04_complement import complement
from r10_inner import ratios
from r10_outer import ratio_above

if __name__=='__main__':
    s,e,t,d=D(261),D(265),D('.426'),D('.005')
    c=complement(s,e,t); cc=complement(s,e,t,D(2).ln())
    assert D('.165')*s-8*D(2).ln()>32
    assert max(ratios(11,0,32)[1])<D('.22475')
    assert max(ratio_above(29,D(40),D('2.57')))<D('.30453')
    costs,_,fixed=tune_cuts(s,e,t,('.165','.240'),d,low_scale=D('.22475'),
                           use_sperner=True,middle_bound=c,low_outer_bound=c,mid_abel=True,
                           new_low_lee=True,mask_shell=True,outer_colour=True,high_outer_bound=cc)
    assert costs[1:]==(D('.170'),D('.230'))
    switched=main(s,e,t,d)
    assert switched+fixed+costs[0]+D('1e-13')<D('1.231617363')
    term=s*s*(2*(-D('.093')*s).exp()+(-s/2).exp()+(-D('.674')*s).exp()+(-s).exp())/D('.74')
    assert term<D('6e-6')
    for low,high,ordinary,margin in ((261,263,'4.133922023437','.00487823'),(263,265,'4.133067250475','.00573300')):
        total=D('1.231617363')+D(ordinary)+D('6e-6')
        assert D('5.37042362281948')-total>D(margin)
        print(low,high,switched,costs,fixed,term,total,D('5.37042362281948')-total,flush=True)
