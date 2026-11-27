"""Full conditioned exterior bills on 275--280 and 280--285, including terminal debit."""
from decimal import Decimal as D
from r04 import tune_cuts
from r04_switch import main
from r04_complement import complement
from r10_outer import ratio_above


def totals(s,e,t,width):
    s,e,t,width=map(D,(s,e,t,width))
    a,b=D('.093'),D('.326')
    assert s>=275 and b*s>=89
    assert min((t-D('.230'))*s,(t-D('.170'))*s)>=40
    assert D('.170')*s-8*D(2).ln()>40
    assert max(ratio_above(29,D(40),D('2.57')))<D('.30453')
    middle,_,fixed=tune_cuts(s,e,t,('.174','.213'),width,
                          low_scale=D('.22191'),use_sperner=True,
                          middle_bound=complement(s,e,t))
    switch=main(s,e,t,width)
    terminal=s*s*(2*(-a*s).exp()+(-s/2).exp()+(-(1-b)*s).exp()+(-s).exp())/D('.74')
    assert terminal < D('2e-6')
    return switch,middle,fixed,terminal


if __name__=='__main__':
    for s,e,delta,conversion,ordinary,net,margin in (
        (275,280,'.0035','1.221814599','1.818811244','3.0435975914','.00296974'),
        (280,285,'.003','1.217098462','1.816695594','3.04440238155','.01060632'),
    ):
        switch,middle,fixed,terminal=totals(s,e,'.429',delta)
        assert middle[1:]==(D('.170'),D('.230'))
        assert switch+middle[0]+fixed+D('1e-13')<D(conversion)
        outside=D(conversion)+D(ordinary)+D('2e-6')
        assert D(net)-outside>D(margin)
        print(s,e,switch,middle,fixed,terminal,outside,D(net)-outside,flush=True)
