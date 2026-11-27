"""Switched main term on a closed real box with the excluded lower strip."""
from decimal import Decimal as D
from r04 import tune_cuts
from r04_450_bands import tri,E,Elo,delta,ell,finite_prime_error,mass_error

def main(low,high,t,width='.001',b='.326',a='.093',strong_strip=False,average_bins=False,strong_first=False,strip_ratio=8,variable_strip=False,local_main_moment=False,linear_coefficient=None):
    S,H,t,b,a=map(D,(low,high,t,b,a))
    delta=D(width);ell=(1+delta).ln()
    assert D('.001')<=delta<=D('.015') and (delta<=D('.01') or 220<=S<=H<=230)
    assert D('.093')<=a<b<D(1)/3 and b>=D('.326')
    strip_ratio=D(strip_ratio)
    assert S>=220 and b*S>=72 and strip_ratio>1
    assert variable_strip or (1-3*b)*S/2>strip_ratio.ln()
    assert (strip_ratio==8 and not variable_strip) or strong_strip
    # The first-moment bound is valid for log U>=40; for the higher
    # moments and the excluded strip use their explicit Schoenfeld errors.
    lam=S/3
    assert 68*lam**2*(-lam/2).exp()/(8*D('3.14159265358979323846'))+238*(600*(-lam).exp())**3<D('.001')
    lam=b*S
    assert 8*lam**2*(-lam/2).exp()/(8*D('3.14159265358979323846'))+8*(600*(-lam).exp())**2+4*(-lam).exp()<D('.00001')
    assert D('1.27036283')-D(17)/D('.757')*(-t*S/6).exp()>D('1.2703')
    multiple=t+D('2.5406')/H
    total=0
    for area,x,y,v in zip(tri(a,b),(a,b),(b,1/D(3)),(D('.5'),D(1))):
        area_error=max(2/S**2,D('.65')*mass_error(S,x)+D('4.3')*finite_prime_error(b*S-ell))
        total+=v*(area+area_error+((y/x).ln()+mass_error(S,x))*(24*ell/S+8/S**2))
    geometric=(1+delta)**2
    if average_bins:
        # Move p2/W into the short column; its sup and the reduced long
        # column cancel in every old discrepancy bound. Only the positive
        # main mass changes, from a worst factor to the bin average.
        assert 220<=S<=H<=350 and 1/b+1/(D(1)/3-ell/S)<D('6.2')
        assert (1+delta)**2/(D(1)/3-ell/S)<D('3.1')
        bins=2+((1-a)/2-b)*H/ell
        assert bins*D('3.1')*finite_prime_error(b*S)<8/S**2
        # The full separated reflection product is <=1 in this range.
        harmonic=sum(D(1)/j for j in range(1,33))
        assert (1+delta)*(1-harmonic/H)/(1-2*(-S).exp())<1
        geometric=((1+delta)**2-1)/(2*ell)*(D('6.2')*ell/S).exp()
    moment=D('.152')
    if strong_first:
        lam=S/3
        # F(t)=t^2(1+.51/log t)/(2 log t) dominates the integral
        # primitive from exp(52); absorb the initial mass and theta error.
        assert lam>=72 and 2*lam**2*(104-2*lam).exp()+lam**3*(-lam/2).exp()/(2*D('3.14159265358979323846'))<D('.001')
        assert 3*D('.511')-D('.999')*(D('1.5')-D(1)/33-D(1)/34)<D('.095')
        moment=D('.095')
    linear=D(linear_coefficient) if linear_coefficient is not None else None
    if linear is not None:assert linear>0
    prefactor=(E/multiple if linear is None else linear)/(1-2*(-S).exp())
    if local_main_moment:
        assert strong_first and average_bins
        # Retain 1/log U in the positive first-moment correction instead
        # of replacing all log U by L/3. Enlarge alpha/ beta endpoints
        # in the positive 1/(beta*(1-alpha-beta)^2) integral.
        assert 1/b+2/(D(1)/3-ell/S)<D('9.2')
        assert 2/(b*(D(1)/3-ell/S)**2)<60
        assert (1+delta)**2/(D(1)/3-ell/S)**2<D('9.3')
        assert bins*D('9.3')*finite_prime_error(b*S)<24/S**2
        total2=D(0)
        for x,y,v in ((a,b,D('.5')),(b,1/D(3),D(1))):
            step2=(y-x)/128
            val=D(0)
            for j in range(128):
                left=x+j*step2;right=left+step2
                c=1-right; lo=max(left,b); hi=(1-left)/2
                if hi<=lo:continue
                integ=((hi/lo).ln()+((c-lo)/(c-hi)).ln())/c**2+(1/(c-hi)-1/(c-lo))/c
                val+=((right/left).ln()+mass_error(S,left))*integ
            total2+=v*(val+((y/x).ln()+mass_error(S,x))*(60*ell/S+24/S**2))
        geo2=((1+delta)**2-1)/(2*ell)*(D('9.2')*ell/S).exp()
        power=D('.999')*(D('1.5')-D(1)/33-D(1)/34)-D('1e-30')
        total=prefactor*((1-power/H)*geometric*total+D('.511')/S*geo2*total2)
    else:
        total*=geometric*(1+moment/S)*prefactor
    step=(b-a)/16
    strip=sum(4*(((a+(j+1)*step)/(a+j*step)).ln()-mass_error(S,a+j*step))/(1-a-j*step)**2 for j in range(16))
    polynomial=min(D('.986') if S>=300 else D('.985'),1-D('4.06')/S-D('1e-33'))
    m1,m3=D('.499'),D('.249')
    if strong_strip:
        # Schoenfeld by Abel on f(t)=t^j/log t, j=1,3. The first two
        # positive terms of 1/log t give the following normalized moments.
        lam=b*S; r=(1-a)/2; M=r*H
        err=lam**2*(-lam/2).exp()/(4*D('3.14159265358979323846'))+2*lam*(-lam).exp()
        assert err+2*600**2*(-2*lam).exp()<D('1e-12')
        m1=D('.5')+D('.25')/M-D('1e-12')
        def third_moment(d):
            inv=d**-4
            return (1-inv)/4+((1-inv)/16-d.ln()*inv/4)/M-D('1e-12')
        m3=third_moment(strip_ratio)
    strip_mass=strip*m3
    if variable_strip:
        strip_mass=D(0)
        for j in range(16):
            x=a+j*step;y=x+step
            slack=(1-y-2*b)*S/2
            d=next((D(v) for v in ('8','6','4','3','2','1.5','1.1') if D(v).ln()+D('1e-30')<slack),None)
            if d is None:continue
            mass=max(D(0),(y/x).ln()-mass_error(S,x))
            strip_mass+=4*mass*max(0,third_moment(d))/(1-x)**2
    return total-strip_mass*(Elo/multiple if linear is None else linear-D('1e-30'))/H*polynomial*m1/(1+delta)**3+D('1e-14')

if __name__=='__main__':
    for s,t in ((295,'.430'),(290,'.429'),(285,'.428'),(280,'.427'),(300,'.432')):
        price,unused,fixed=tune_cuts(s,s+5,t,('.170','.213'))
        assert (D(t)-D('.230'))*s>=40
        print(s,t,main(s,s+5,t),fixed+D('.30453')*price[0],price[1:],flush=True)
