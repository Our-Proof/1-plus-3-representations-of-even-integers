"""270--275 closed box: conditioned full ordinary upper and switched bill."""
from decimal import Decimal as D
from r04 import tune_cuts
from r04_switch import main
from r04_complement import complement
from r10_outer import ratio_above
from r10_inner import ratios

if __name__=='__main__':
    s,e,t,d=D(270),D(275),D('.429'),D('.004')
    c=complement(s,e,t)
    assert D('.170')*s-8*D(2).ln()>40
    assert max(ratios(11,0,40)[1])<D('.22191')
    assert max(ratio_above(29,D(40),D('2.57')))<D('.30453')
    costs,_,fixed=tune_cuts(s,e,t,('.174','.213'),d,low_scale=D('.22191'),
                           use_sperner=True,middle_bound=c,low_outer_bound=c,mid_abel=True)
    assert costs[1:]==(D('.170'),D('.230'))
    switched=main(s,e,t,d)
    assert switched+fixed+costs[0]+D('1e-13')<D('1.224466135')
    term=s*s*(2*(-D('.093')*s).exp()+(-s/2).exp()+(-D('.674')*s).exp()+(-s).exp())/D('.74')
    assert term<D('3e-6')
    total=D('1.224466135')+D('4.143670972563')+D('3e-6')
    assert total<D('5.368140108')
    assert D('5.37040862688131')-total>D('.00226851')
    print(switched,costs,fixed,term,total,D('5.37040862688131')-total)
