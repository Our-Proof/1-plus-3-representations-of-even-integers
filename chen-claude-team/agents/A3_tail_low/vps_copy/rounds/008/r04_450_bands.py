"""Independent triangle masses and column norms on closed boxes below log N=500."""
from decimal import Decimal as D
from functools import lru_cache
from math import factorial, isqrt
from r04_endpoints import shell, ln2, delta, ell
from r04_endpoint_scalars import E, Elo, U, f_lower, rc
import argparse
FINE=3072
PI_LO=D('3.14159265358979323846')
def finite_prime_error(logx):
    return (3*logx+6)*(-logx/2).exp()/(8*PI_LO)+D('1e-30')

def mass_error(L,x):
    # The mixed finite-Büthe and high Schoenfeld guard is in
    # rounds/010/lead_reciprocal_guard.py. The pure Schoenfeld branch
    # already suffices for L>=246.
    if L>=179 and x>=D('.093'):return 2/L**2
    return max(2/L**2,finite_prime_error(x*L))
def integral(lo,hi,fn):
    step=(hi-lo)/FINE
    return sum(step*fn(lo+i*step,lo+(i+1)*step) for i in range(FINE))
@lru_cache(None)
def gcd_moments(merged=False):
    # Exact arithmetic identifies the support. All positive scalar errors are guarded below.
    K=32768
    weights=[D(0)]*K
    weights[1]=D(1)
    low=[n for n in range(K)]
    for p in range(3,isqrt(K)+1,2):
        if low[p]==p:
            for n in range(p*p,K,2*p):
                if low[n]==n:low[n]=p
    sums=[]; m=x=y=D(0)
    for j in range(15):
        for i in range(max(1,2**j+1 if j else 1),2**(j+1),2):
            if i!=1:
                p=low[i]
                if (i//p)%p:weights[i]=weights[i//p]*D(p-(3 if merged else 1))/(2*(p-2))
            l=D(i).ln(); m+=weights[i];x+=weights[i]*l;y+=weights[i]*l*l
        sums.append((m,x,y))
    return sums
def independent_head(L,R,t):
    from r04_endpoints import p1000
    guard=D('1.60'); fac=D('9.354')*((1+t)*R/(998*D(1000).ln())).exp()/(t*L/2)**2
    def ratio(lo,hi):
        return (D(2)/3)*(D(3)/8*hi+3)**D('1.5')/D(6).sqrt()*D(40320).sqrt()/(D(4)/9*lo+8)**4
    lo=ln2+D('.205')*L
    risk=max(ratio(lo,lo),D(2)/3*(-5*lo/72).exp()*(D(3)/8*lo+2)/D(2).sqrt()*D(5040).sqrt()/(D(4)/9*lo+7)**D('3.5'))
    hr=ratio(ln2+t*L,ln2+t*R)
    total=D(2)**-60
    for j in range(60):
        X=2**(j+1); u=(j+1)*ln2
        f=guard+u/2
        g=P=1;mx=f**2
        for p in p1000:
            g*=p
            if g>X:break
            P=P*D(p-1)/(p-2)
            mx=max(mx,P*(f-D(g).ln()/2)**2)
        old=min(1,fac*mx)
        m,x,y=gcd_moments()[min(j,14)]
        s=f*f*m-f*x+y/4
        if j>=15:
            K=D(32768); left=f-K.ln()/2
            integral=X*(guard**2+guard+D('.5'))-K*(left**2+left+D('.5'))
            s+=(D(2)/3)*(left**2+integral/2)
        colour=fac*(s+D('1e-30'))*(1+D('1e-33'))
        if colour*risk<=1:old=min(old,colour*hr)
        total+=D(2)**(-j-1)*old
    return total+D('1e-33')
def rectangle(L,R,t,a,b,new=False,stratified=False,top_abel=False,diagnostic=None,width='.001',new_low_lee=False,medium_geometry=None,layer_diagnostic=None,adaptive_layers=False):
    delta=D(width);ell=(1+delta).ln()
    g=D(4)/9; seed=D('.205'); h=t*L
    up=(1+delta)*L**2/U
    pi_long=D('1.015') if L<225 else D('1.014') if L<300 else D('1.012') if L<350 else D('1.01')
    outer=D('2.05')*(1+3*h/2+3*h**2/8+h**3/48)
    u=g*(h+ln2)+8;c=g*(seed*L+ln2)+7
    p2=(-D(5)/9*ln2).exp()*(1+g*ln2/c)**D('3.5')
    def gs(k,r):
        if not k:return 1+(r-b)*L/ell
        if k>0:return (k*(r*L+ell)).exp()/(1-(-k*ell).exp())
        return (k*b*L).exp()/(1-(k*ell).exp())
    cap,_=shell(L,R,t,D('1.60'),True,True)
    if new:
        head_fn=new if callable(new) else independent_head
        cap=min(cap,head_fn(L,R,t))
    if top_abel:
        assert new
        # Reverse-aligned shells require a larger fourth tail and a fresh risk test.
        cap=head_fn(L,R,t)*D(3)/8
    third_ratio=D(1) if not callable(top_abel) else top_abel(L,R,t)
    parts=[]
    for v,r,x,y in ((D('.5'),(1-a)/2,a,b),(D(1),(1-b)/2,b,1/D(3))):
        norm=(D('1.000001')*pi_long*((y/x).ln()+mass_error(L,x))).sqrt()*delta.sqrt()/(b*L)
        z8=up*v*norm/D(factorial(8)).sqrt()
        z7=up*v*norm/D(factorial(7)).sqrt()
        vals=[
            cap*z8*gs(0,r)*24*D('2.05')*u**4*((t-D('.5'))*L).exp(),
            z8*gs(D('-.5'),r)*6*(u+g*ln2)**5*outer/(5*g*ln2),
            z7*gs(D('.5'),r)*6*2**g*(u-1)**D('3.5')*D('7.70')*((g*t-D('.5'))*L).exp()/(1-2**(-g)),
            z7*gs(0,r)*3*2**g*outer*c**D('3.5')*(-5*seed*L/9).exp()/(1-p2),
            up*v*gs(D('-.25'),r)*L**2*outer*(1+seed*L)**2*((seed-D('.25'))*L).exp()*D('.081')/(a*L),
            up*v*gs(0,r)*outer*D('15.1')/((1-(-a*L).exp())*a*L)*(-a*L).exp(),
        ]
        if stratified:
            partitions=96
            if adaptive_layers:
                from decimal import ROUND_CEILING
                partitions=min(96,max(1,int(((r-b)*R/ell).to_integral_value(rounding=ROUND_CEILING))))
            low_conductor_sum=D(0)
            variable_fourth=variable_fifth=D(0)
            pcache={}
            if L<370:
                positive=lambda x:D('2.05')*(1+3*x/2+3*x**2/8+x**3/48)
                division=([(1,D('.230'),D('.170'))] if L<310 else [(1,D('.225'),D('.160'))]) if L<350 else [(pos,D(pos)/1000,D(pos)/1000) for pos in range(185,214,2)]
                for pos,kh,kl in division:
                    k0=kh; vv=k0*L
                    six=7+g*(vv+ln2)
                    tail=(-D(5)/9*ln2).exp()*(1+g*ln2/(six-g*ln2))**D('3.5')
                    p4=2*(up*v*delta.sqrt()/L/D(factorial(7)).sqrt())*3*2**g*positive(h-vv)*six**D('3.5')*(-5*vv/9).exp()/(1-tail)
                    k0=kl;vv=kl*L
                    sp=vv-D(256).ln()
                    compact=positive(h-sp)*(1+vv+vv**2/8)+positive(h)*(1+sp+sp**2/8)/256
                    p5=up*v*L**2*compact*((k0-D('.25'))*L).exp()*(D('.09') if L<300 else D('.085') if L<350 else D('.075'))/(a*L)
                    pcache[pos]=(p4,p5)
            weighted={k:D(0) for k in (D(0),D('-.5'),D('.5'))}
            for j in range(partitions):
                left=b+(r-b)*j/partitions;right=b+(r-b)*(j+1)/partitions
                hi=min(y,1-2*left)
                if v==1:hi=min(hi,right+ell/L)
                if hi<x:continue
                den=max(left,1-right-hi)
                density=(D('1.000001')*pi_long*((hi/x).ln()+mass_error(L,x))/(left*den)).sqrt()
                if L<425:
                    # Integrate the denominator of the long column over p1 instead of freezing at hi.
                    steps=16
                    ex=(hi-x)/steps
                    total_inv=D(0)
                    if hi==x:
                        total_inv=mass_error(L,x)/den
                    else:
                        for k1 in range(steps):
                            v1=x+k1*ex;v2=v1+ex
                            prime_error=D('.25')*v1*L*(-v1*L/2).exp()
                            total_inv+=((v2/v1).ln()+prime_error)/max(left,1-right-v2)
                    density=min(density,(D('1.000001')*pi_long*total_inv/left).sqrt())
                m=1+(right-left)*R/ell
                if callable(top_abel):
                    low_factor=(min(D(0),hi/2-(1-right)/4)*L).exp()
                    if L<425:
                        low_factor*=min(1,(1+1/(1-2/(a*L)))*a/(2*min(hi,(1-right)/2)))
                    local_fifth=low_factor*(-left*L/4).exp()*(1-(-ell*m/4).exp())/(1-(-ell/4).exp())
                    raw_fifth=local_fifth
                    if new_low_lee:
                        assert 220<=L<=R<=350 and b>=D('.326') and delta<=D('.015') and (delta<=D('.01') or R<=230)
                        old_lee=D('.09') if L<300 else D('.085') if L<350 else D('.075')
                        if L<230 or delta>D('.01'):
                            good,tail=D('.085'),D('.100')
                        elif L<240:
                            good,tail=D('.081'),D('.095' if delta>D('.005') else '.094')
                        elif delta>D('.005'):
                            good,tail=D('.077'),D('.091')
                        else:
                            good,tail=D('.071' if L>=260 else '.074' if L>=250 else '.077'),old_lee
                        local_fifth*=(good if v==1 or right<=D('.38') else tail)/old_lee
                    low_conductor_sum+=local_fifth
                    if L<370:
                        key=min(pcache,key=lambda ix:pcache[ix][0]*density*m+pcache[ix][1]*local_fifth)
                        variable_fourth+=pcache[key][0]*density*m
                        variable_fifth+=pcache[key][1]*local_fifth
                local_geometry={}
                for k in weighted:
                    if not k:vv=m
                    else:
                        e=k*((right*L+ell) if k>0 else left*L)
                        vv=e.exp()*(1-(-abs(k)*ell*m).exp())/(1-(-abs(k)*ell).exp())
                    weighted[k]+=vv*density
                    if layer_diagnostic is not None:local_geometry[k]=vv*density
                if layer_diagnostic is not None:
                    assert callable(top_abel) and L<300
                    layer_diagnostic.append((v,local_geometry[D(0)],local_geometry[D('-.5')],local_geometry[D('.5')],local_fifth,raw_fifth,v==1 or right<=D('.38'),left,right,x,min(hi,(1-right)/2)))
            if medium_geometry is not None:
                scale=(D('.335')/pi_long).sqrt()*delta.sqrt()/L*(1+delta)/(1-2*(-L).exp())
                medium_geometry.append((scale*weighted[D(0)],scale*weighted[D('-.5')],scale*weighted[D('.5')]*(-L/2).exp()))
            prior=(D('1.000001')*pi_long*((y/x).ln()+mass_error(L,x))).sqrt()/b
            if callable(top_abel):
                vals[4]*=min(D(1),low_conductor_sum/gs(D('-.25'),r))
            for j,k in enumerate(map(D,('0','-.5','.5','0'))):
                vals[j]*=min(D(1),weighted[k]/(prior*gs(k,r)))
        if stratified is True:
            vals[4]*=(D('.05823') if L>=450 else D('.065') if L>=385 else D('.066') if L>=375 else D('.069'))/D('.081')
            def marked(ex):
                vv=(t-ex)*L
                if vv<0:return D(0)
                oh=D('2.05')*(1+3*vv/2+3*vv**2/8+vv**3/48)
                return D('4.537')*oh*(-ex*L).exp()/(ex*L)
            vals[5]=up*v*gs(0,r)*(D('8.792')*delta*marked(a)/(a*L**2)+marked(b))
        if top_abel and L<425:
            polynomial=lambda x:D('2.05')*(1+3*x/2+3*x*x/8+x**3/48)
            small=seed*L;split=small-D(256).ln()
            short_outer=polynomial(h-small)
            vals[1]*=short_outer/outer
            vals[3]*=short_outer/outer
            vals[4]*=(polynomial(h-split)*(1+small+small**2/8)+outer*(1+split+split**2/8)/256)/(outer*(1+small)**2)
        if top_abel:
            vals[2]*=third_ratio
            new_ratio=(-D(5)/9*ln2).exp()*(1+g*ln2/(c-g*ln2))**D('3.5')
            vals[3]*=2*(1-p2)/(1-new_ratio)
        if L<370 and callable(top_abel):
            vals[1]*=polynomial(h-D('.185')*L)/polynomial(h-seed*L)
            vals[3]=variable_fourth
            vals[4]=variable_fifth
        if L<350:
            # Reflect in n/X directly in the high-conductor quadratic form.
            # The separate Lee-per-character column remains a layer integral.
            for k in range(4):vals[k]*=D('.60')
            length_ratio=D('.03164') if delta==D('.001') else (delta+(-b*L).exp()).sqrt()+D('1e-30')
            vals[2]*=length_ratio;vals[3]*=length_ratio
        parts.append(sum(vals))
        if diagnostic is not None:diagnostic.append(tuple(vals))
    return (*parts,cap)
@lru_cache(None)
def tri(a,b):
    ret=[]
    for x,y in ((a,b),(b,1/D(3))):
        ret.append(integral(x,y,lambda v,w:((1-v-max(v,b))/max(v,b)).ln()/(v*(1-v))))
    return ret
def budget(l,r,s,t0,fee,small,ast='.093',bst='.325',cut='.21',net0=None,tone='.474',gcd=False,stratified=False,top_abel=False,cancel_ap=False,rectangle_values=None):
    L,R,ts,t,D1,D2,a,b,c=map(D,(l,r,s,t0,fee,small,ast,bst,cut))
    s1=D(tone)/a;gain=D('1.26')/R
    switch_gain=gain
    if L<425:
        ordinary_gain=D('1.2695') if L>=400 else D('1.2690') if L>=375 else D('1.2680') if L>=350 else D('1.26') if L>=300 else D('1.245')
        assert D('1.27036283')-(D(17)/D('.757'))*(-(ts-b)*L/6).exp()>ordinary_gain
        assert D('1.27036283')-(D(17)/D('.757'))*(-t*L/6).exp()>D('1.2703')
        gain=ordinary_gain/R;switch_gain=D('1.2703')/R
    # Full-column moments have log U >= L/3.  The lower strip uses W >= exp(89).
    assert (1-3*b)*L/2>D(8).ln() and L>=275 and b*L>=89 and (ts-b)*L/2>21
    def den(x):
        w=(ts-x)/2
        u=(ts-c)/2
        er=0 if w<=a else (w+D('1.60')/L)*(w/a).ln()-(w-a)
        finite=(max(0,u-a)+D('1.60')/L)/(a*L)**2
        if L<425:
            # Lee--Nosal (5) on every [z,t], followed by the decreasing function of p.
            finite= D('.25')*a*L*(-a*L/2).exp()*(max(0,w-a)+D('1.544')/L)
            er=0 if w<=a else (w+D('1.544')/L)*(w/a).ln()-(w-a)
        return w+gain-(1+D('1e-10' if L<350 else '1e-12'))*(er+finite)
    first=D(net0) if net0 else (D('.5')-D('1e-14'))*(1-D('1e-7'))*(f_lower(s1)-108*D('.000047127')*rc(s1))/a-D1
    ecut=(D('.25')*c*L*(-c*L/2).exp() if L<425 else 2/L**2)
    outer=D('0.25')*E/(1-D('1e-15'))*(integral(c,b,lambda u,v:1/(u*den(v)))+ecut/den(b))
    relative=(D('2162.518') if R<=450 else D('2485.727'))*(-(ts-b)*L/6).exp()
    ap=D('.269')*(1+relative)**2/(2*U)*((ts-D('.5'))*L).exp()*(integral(c,b,lambda u,v:1/(u*den(v)**2))+2/(L*den(b))**2)
    switch=0
    for val,x,y,v in zip(tri(a,b),(a,b),(b,1/D(3)),(D('.5'),D(1))):
        switch+=v*(val+2/L**2+((y/x).ln()+2/L**2)*(24*ell/L+8/L**2))
    switch*=(1+delta)**2*(1+D('.152')/L)*E/((1-2*(-L).exp())*(t+2*switch_gain))
    step=(b-a)/16
    strip=sum(4*((1+step/(a+i*step)).ln()-2/L**2)/(1-a-i*step)**2 for i in range(16))
    strip_factor=D('.99') if L>=406 else D('.989') if L>=369 else D('.988') if L>=340 else D('.987') if L>=313 else D('.986') if L>=300 else D('.985')
    switch-=strip*Elo/((t+2*switch_gain)*R)*strip_factor*D('.499')*D('.249')/(1+delta)**3
    if callable(cancel_ap):
        total=D(0); ncoarse=48; fine=64
        error=D('.25')*c*L*(-c*L/2).exp()
        for i in range(ncoarse):
            left=c+(b-c)*i/ncoarse;right=c+(b-c)*(i+1)/ncoarse
            coeff=cancel_ap(L,R,(ts-right)/2,(ts-left)/2,a)
            dx=(right-left)/fine
            for j in range(fine):
                x=left+j*dx;y=left+(j+1)*dx
                total+=coeff*((y/x).ln()+error)/den(y)**2
        ap=D('.269')/(2*U)*((ts-D('.5'))*L).exp()*total
    elif cancel_ap:
        e3=D('2486')*D(3)**(D(1)/3)*(-(ts-b)*L/6).exp()
        ratio=max(D('.5'),1-D(2)/9*(max(0,1-e3)/(1+relative))**2)
        ap*=ratio
    if rectangle_values is None:
        p,q,cap=rectangle(L,R,t,a,b,gcd,stratified,top_abel)
    else:
        p,q=rectangle_values
    terminal=max(D('1.01e-6'),L**2/U*(2*(-a*L).exp()+(-L/2).exp()+(-(1-b)*L).exp()+(-L).exp()))
    net=first-outer-ap-switch-p-q-D2-terminal
    print(l,r,s,t0,*(f'{z:.12f}' for z in (first,D2,outer,ap,switch,p,q,net)),flush=True)
    return net
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--gcd',action='store_true')
    args=p.parse_args()
    rows=((480,485,'.4872','.4450','.002605616','2.374870279'),
          (485,490,'.4873','.4455','.002546835','2.373819429'),
          (490,500,'.4874','.4459','.002622783','2.375802283'))
    for row in rows:budget(*row,gcd=args.gcd)
    for L,R,t,fee,first in (
        (450,455,'.4455','2.371636081','5.366566732'),
        (455,460,'.4445','2.370179529','5.366394000'),
        (460,465,'.4455','2.369267019','5.366394000')):
        assert budget(L,R,'.4865',t,'0',fee,bst='.326',net0=first,gcd=True,stratified=True)>D('.00139')
    assert budget(465,475,'.487','.4455','0','2.372862097',bst='.326',net0='5.366394000',gcd=True)>D('.00179')
    assert budget(475,480,'.4875','.445','0','2.286121955',cut='.205',net0='5.366394000')>D('.00717')
