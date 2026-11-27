"""[232,236] using variable recoverable p1 strips; the lower box chooses each W layer's cuts."""
from decimal import Decimal as D
from r04 import tune_cuts
from r04_switch import main
from r04_complement import complement,merged_ratio
from r10_inner import ratios
from r04_layercuts import total as layer_total

if __name__=='__main__':
    assert max(ratios(11,0,32,merged_colours=True)[1])<D('.17635')
    assert merged_ratio()<D('.224886')
    for s,e,t,w,layer,conversion,terminal,lower,uppers in (
        (232,234,'.418','.008',True,'1.148686682','80e-6','5.37054395712962',((232,233,'4.219355582225','.00242169'),(233,234,'4.218992320778','.00278495'))),
        (234,236,'.419','.007',False,'1.147136431','70e-6','5.37057599469745',((234,235,'4.218631145998','.00473841'),(235,236,'4.218302786668','.00506677'))),
    ):
        s,e,t,d,b=map(D,(s,e,t,w,'.332'))
        a=D('.093')
        c=complement(s,e,t,merged_colours=True);cc=complement(s,e,t,D(2).ln(),merged_colours=True)
        if layer:
            rect,adj,fixed,used=layer_total(s,e,t,d,b,pairs=[('.165','.220'),('.170','.225'),('.170','.230'),('.175','.230'),('.175','.235'),('.180','.240')],adaptive_layers=False)
            print('layer cuts',used,flush=True)
        else:
            assert D('.170')*s-8*D(2).ln()>32
            costs,_,fixed=tune_cuts(s,e,t,('.170','.230'),d,low_scale=D('.17635'),
                                   use_sperner=True,middle_bound=c,low_outer_bound=c,mid_abel=True,
                                   new_low_lee=True,mask_shell=True,outer_colour=True,high_outer_bound=cc,
                                   merged_colours=True,mid_geometry=True,jensen_colours=True,reduce_high2=True,b=b)
            assert costs[1:]==(D('.170'),D('.230'))
            rect=fixed+costs[0];adj=costs[0]
        switched=main(s,e,t,d,b=b,strong_strip=True,average_bins=True,variable_strip=True,strong_first=True)
        assert switched+rect+D('1e-13')<D(conversion)
        term=s*s*(2*(-a*s).exp()+(-s/2).exp()+(-(1-b)*s).exp()+(-s).exp())/D('.74')
        assert term<D(terminal)
        for l,h,ordinary,margin in uppers:
            total=D(conversion)+D(ordinary)+D(terminal)
            assert D(lower)-total>D(margin)
            print(l,h,b,switched,adj,fixed,term,total,D(lower)-total,flush=True)
