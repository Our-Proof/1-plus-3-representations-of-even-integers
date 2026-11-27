"""Wide conversion on [265,270] and complete ordinary upper on its two subboxes."""
from decimal import Decimal as D
from r04 import tune_cuts
from r04_switch import main
from r04_complement import complement
from r10_inner import ratios
from r10_outer import ratio_above

if __name__=='__main__':
    s,e,t,d=D(265),D(270),D('.427'),D('.005')
    c=complement(s,e,t)
    assert D('.165')*s-8*D(2).ln()>32
    assert max(ratios(11,0,32)[1])<D('.22475')
    assert max(ratio_above(29,D(40),D('2.57')))<D('.30453')
    costs,_,fixed=tune_cuts(s,e,t,('.165','.240'),d,low_scale=D('.22475'),
                           use_sperner=True,middle_bound=c,low_outer_bound=c,mid_abel=True)
    assert costs[1:]==(D('.165'),D('.240'))
    switched=main(s,e,t,d)
    assert switched+fixed+costs[0]+D('1e-13')<D('1.231899315')
    term=s*s*(2*(-D('.093')*s).exp()+(-s/2).exp()+(-D('.674')*s).exp()+(-s).exp())/D('.74')
    assert term<D('4e-6')
    for low,high,ordinary,margin in ((265,267,'4.132254015278','.00619526'),(267,270,'4.136539986163','.00190929')):
        total=D('1.231899315')+D(ordinary)+D('4e-6')
        assert D('5.37035259571803')-total>D(margin)
        print(low,high,switched,costs,fixed,term,total,D('5.37035259571803')-total,flush=True)
