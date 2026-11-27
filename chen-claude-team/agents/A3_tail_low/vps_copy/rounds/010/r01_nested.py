"""Select a complete medium tree or one of the already audited finite weights per large prefix."""
from r01_medium import D,up,quote
from r01_jointcost import certify
from r01_reverse import upper_table
from r01_qsum import price as abel_q_price

def audit(lo,hi,step,one_sided=False):
    a=D('.093');c=D('.21')
    profiles=upper_table(lo,hi,a,D('.492'),step,True,D('.269'),True,True,True,True,True,False,
                         lambda B,plus: quote(lo,hi,a,step,True,B,plus,one_sided))
    start=a*lo;end=c*lo
    harm=min(2/lo**2,2*start*(-start/2).exp())+D('1e-28')
    scale=1/(1-(-start).exp())
    res=D(0)
    for b in range(int(start/step)+1,up(end/step)+1):
        l=max(start,(b-1)*step);h=min(end,b*step)
        if l<h:res+=profiles[b]*(((h/l).ln()+harm)*scale+D('1e-27'))
    abel_price=abel_q_price(profiles,a,c,lo,step) if a*lo>=D('24.4').ln() else res+D('1e-20')
    yield 'upper',min(res+D('1e-20'),abel_price)
    vals=certify(lo,hi,a=a,triangle=True,allcounts=True,step=step,t1=D('.496'),
                 lower_only=True,ap_constant=D('.269'),dense=True,wide=True,signed=True,bonf=True,
                 extra_price=lambda B,plus:quote(lo,hi,a,step,False,B,plus,one_sided))
    yield 'lower',sum(vals)+D('1e-20')

if __name__=='__main__':
    import sys
    from decimal import ROUND_CEILING
    lo,hi,step=map(D,sys.argv[1:4])
    for name,v in audit(lo,hi,step,'--one-sided' in sys.argv):
        print(lo,hi,step,name,v.quantize(D('1e-9'),rounding=ROUND_CEILING),flush=True)
