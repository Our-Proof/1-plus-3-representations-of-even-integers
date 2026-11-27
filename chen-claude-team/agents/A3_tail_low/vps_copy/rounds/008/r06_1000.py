"""Compute the common scalar allowance and the first verified log-N box."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'005'))
from r06_middle import costs as middle_costs
from r06_xi import head
from r03_higher import D,Q,d,low,high,upper_eg,lower_eg

L=D(1000); a,b=Q('.093'),Q('.314'); third=Q(1,3)
t1=t2=Q('.474'); n=2048
delta=D('.001'); ell=(1+delta).ln(); eps=D('.000047127'); eta1=D('.000870182')
T=D(1000); rho=(T+1)/(T+2)*(1-2*(-L).exp())
U=D('.74'); v=D('1e-10')

def correction(s):
    return D(1) if s<=2 else (2-d(s)).exp()*(3/d(s) if s>=3 else 1)


def compute(cut, t3, ts, ceiling=1000, middle_charge='.037553', first_eta=None,
            first_ap=None, lower=1000, mean=False, two_colour=False,
            triangle=False, small_depth='.474', large_prime='.314',
            sharp_pi=False, extended=False, prime_norm=False, joint=None,
            subtract_lower_primes=False, lower_depth='.474', regional_norm=False,
            small_prime='.093', align_top=False, compact_conductors=False,
            conductor='.205', trim_ordinary=False, cancel_three=False):
    L=D(lower)
    a=Q(small_prime)
    t2=Q(small_depth)
    t1=Q(lower_depth)
    b=Q(large_prime)
    T=D(0) if triangle else D(1000)
    rho=(T+1)/(T+2)*(1-2*(-L).exp())
    v=D('1e-6') if L<400 else D('1e-7') if L<500 else D('1e-8') if L<800 else D('1e-10')
    ts=Q(ts); ceiling=D(ceiling)
    eta=eta1 if first_eta is None else D(first_eta)
    cut=Q(cut); t3=Q(t3); s=t1/a
    m0=(1-v)/d(a)*(low(s)-108*eps*correction(s)-eta)
    guard=D('1.60') if mean else D(5)
    ymax=d((ts-cut)/2); finite=(max(D(0),ymax-d(a))+guard/L)/(d(a)*L)**2
    def sel(x):
        w=d((ts-x)/2); excess=(w+guard/L)*(w/d(a)).ln()-(w-d(a)) if w>d(a) else D(0)
        return upper_eg/(w+D('1.26')/ceiling-(1+D('1e-12'))*(excess+finite))
    def trimmed_ap(u):
        w=d((ts-u)/2)
        cap=D('2485.727') if ceiling>450 else D('2162.518') if ceiling>400 else D('1826.244')
        assert D(350)<=L<=ceiling<=500
        local_error=cap*(-w*L/3).exp()
        removed=D(0)
        if w>d(a):
            log_y=(w-d(a))*L-(D('1.04')*w/d(a)).ln()
            if log_y>0:
                numerator=log_y+D('.27')*(1-(-log_y).exp())-D('33.7')*(-log_y/3).exp()
                removed=max(D(0),numerator)/(w*ceiling)
        charge=(1+local_error-removed)**2
        if cancel_three:
            top3=ceiling+D(3).ln()
            cap3=D('2485.727') if top3>450 else D('2162.518') if top3>400 else D('1826.244')
            assert top3<=500
            error3=cap3*((D(3).ln()-w*L)/3).exp()
            visible=max(D(0),1-error3-removed)
            charge-=D(2)/9*visible**2
        return charge
    old=new=api=D(0);cs=[D(0),D(0)]
    for j in range(n):
        x=a+(cut-a)*j/n; y=a+(cut-a)*(j+1)/n
        lo,hi=(t2-y)/a,(t2-x)/a
        old+=d((y-x)/x)*(high(lo,hi)+106*eps*correction(lo))
        x=cut+(b-cut)*j/n; y=cut+(b-cut)*(j+1)/n
        weight=sel(y)
        new+=d((y-x)/x)*weight
        if mean:
            api+=d((y-x)/x)*(weight/upper_eg)**2*(trimmed_ap(y) if trim_ordinary else 1)
        for k,(ll,rr) in enumerate(((a,b),(b,third))):
            x=ll+(rr-ll)*j/n; v0=max(b,x)
            cs[k]+=d((rr-ll)/n/(x*(1-x)))*d((1-x-v0)/v0).ln()
    k=(t2-cut)/a
    small_main=(1+v)/d(a)*(old+2*(high(k,k)+106*eps*correction(k))/L**2)
    if joint is not None:
        small_main=D(0)
    prime_correction=max(D('1e-15'),(-d(a)*L).exp())
    m1=(small_main+new+2*sel(b)/L**2)/(2*(1-prime_correction))
    def triple(c,ll,rr):
        pi_guard=D('3.056') if sharp_pi else D(4)
        reflection=rho+pi_guard/L+delta/(1+delta)/(T+2)+D('1e-30')
        if triangle:
            moment=D('.152') if prime_norm else D('1.59')
            reflection=(1+delta)/(2*(1-2*(-L).exp()))*(1+moment/L)
        return (1+delta)*reflection*2*upper_eg/(d(t3)+D('2.52')/ceiling)*(c+2/L**2+(d(rr/ll).ln()+2/L**2)*(24*ell/L+8/L**2))
    ms=triple(cs[0],a,b)/2+triple(cs[1],b,third)
    if subtract_lower_primes:
        assert triangle and prime_norm and d(1-3*b)*L/2>D(8).ln()
        lower_integral=D(0)
        for j in range(16):
            x=a+(b-a)*j/16; y=a+(b-a)*(j+1)/16
            lower_integral+=4*(d(y/x).ln()-2/L**2)/d(1-x)**2
        strip_weight=min(D('.99'),1-sum(1/D(k) for k in range(1,33))/L)
        ms-=lower_eg/(d(t3)+D('2.52')/ceiling)/ceiling*strip_weight*D('.499')*D('.249')*lower_integral/(1+delta)**3
    gm=D('.269') if triangle else D('1.675')
    ordinary_ap=D(middle_charge)+(D('.00011541')*gm/(D('.213')*L) if first_ap is None else D(first_ap))
    if joint is not None:
        ordinary_ap+=D(joint)
    # Short Selberg support: sum |lambda| <= 2.17 rho_Q R/G, rho_Q^2 P_N < .47.
    wmin=upper_eg/sel(b)
    large_ap=gm*D('2.17')**2*D('.47')*upper_eg**2/(2*U*wmin**2)*((d(ts)-D('.5'))*L).exp()*(d(b/cut).ln()+2/L**2)
    if mean:
        rlower=d((ts-b)/2)*L
        assert L>=350 and rlower>=24
        cube=(L.ln()/3).exp()
        relative=17*D('10.281')/D('.757')*(D('1.5')*(cube-1)+cube/L.ln()+L/(1998*D(2000).ln())-rlower/3).exp()
        if L>=500 and rlower>=D('.08')*L:
            relative=min(relative,D('.00458'))
        elif ceiling<=500:
            cap=D('2485.727') if ceiling>450 else D('2162.518') if ceiling>400 else D('1826.244')
            relative=min(relative,cap*(-rlower/3).exp())
        large_ap=gm*(1+relative)**2/(2*U)*((d(ts)-D('.5'))*L).exp()*(api+2/(L*wmin)**2)
        if trim_ordinary:
            large_ap=gm/(2*U)*((d(ts)-D('.5'))*L).exp()*(api+2*trimmed_ap(b)/(L*wmin)**2)
    rect=list(middle_costs(L,d(t3),a=d(a),b=d(b),retain_complement=two_colour,
                           restore_large_only=extended,prime_norm=prime_norm,
                           regional_norm=regional_norm,align_top=align_top,
                           compact_conductors=compact_conductors,conductor=conductor))
    rect[0]*=head(L,d(t3),guard,two_colour,extended,mean_gcd=align_top,align_top=align_top,conductor=conductor)
    if align_top:
        rect[2]*=head(L,d(t3),guard,two_colour,extended,mean_gcd=True,align_top=True,third_ratio=True,conductor=conductor)
    before=rho*(m0-m1)-ms-ordinary_ap-large_ap-sum(rect)-D('1e-6')
    print(str(cut),str(t3),'m0',m0,'m1',m1,'switch',ms,'ordinaryAP',ordinary_ap,large_ap,'rectangle',sum(rect),'balance',before)
    return before

if __name__=='__main__':
    assert compute('.22','.462','.489',1005,'.038343780','.000885629','.000000919')>D('.0385167')
    assert compute('.22','.462','.489',1450,'0','0','0')>D('.07146749')
