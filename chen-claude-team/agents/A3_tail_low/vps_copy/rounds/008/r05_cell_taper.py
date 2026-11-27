"""One reduced AP modulo W, with a majorant at y and minorant at x."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from math import ceil
from r05_cells import W,reflected_ratio

def check():
    with localcontext() as ctx:
        ctx.prec=60
        pi=D('3.14159');t=D(60000);delta=2/t
        u=2*((1+delta)**D('1.5')-1)/(3*delta)
        v=((1+delta)**D('1.5')+1)/delta
        ell=(t/(2*pi)).ln()+D('1e-35')
        k=(v-2*pi*u)/t+D('1e-35')
        a=u*(ell/pi+D('1.067')+2/t)+k*(1/pi+D('.920')/t)
        b=u*(ell**2/(2*pi)+2/t*(ell+1)-D('1.633')-D('.460')/t+D('1.446')/t**2)+k*((1/pi+D('.920')/t)*ell+1/pi+D('5.220')/t)
        c=u*D('7.834')+k*D('1.186')/t
        disc=sum(D(p).ln()*(p-2)/(p-1) for p in (3,5,7,11,13))
        assert a+D('1e-25')<D('4.303') and b+D('1e-25')<D('14.970')
        assert c+D('1e-25')<D('7.835') and disc+D('1e-25')<D('7.888')
        assert v>2*D('3.142')*u
    err=2*(F(2003000000*25,1071)*(F(4303*7888,10**6)+F(14970,1000)+F(7835,1000*5760))+1000)
    ext=F(2*401*10**16*25,60000*5760*1071)
    assert err+ext<5120000000
    print('two-endpoint extra (directed), safe upper',ceil(err+ext),5120000000)
    r=reflected_ratio()
    for h in [10**16,5*10**15,10**15]:
        per=ceil(F(25*h,1071*5760))+5120000000
        print(h,per,h//W-int(per*r))
if __name__=='__main__':check()
