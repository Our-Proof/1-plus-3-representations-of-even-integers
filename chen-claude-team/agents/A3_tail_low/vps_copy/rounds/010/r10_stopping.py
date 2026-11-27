"""A locally stopped sieve with one factorial per equal-tag prime block."""
from decimal import Decimal as D, getcontext
from pathlib import Path
from sys import argv, path
path.insert(0,str(Path(__file__).resolve().parents[1]/'008'))
from r06_stopping import T, EPS, UNIT, TINY, up, weights, gm_multiplier

getcontext().prec=50

def enclose(S,E,step,upper,unlimited=False,medium_price=None,return_state=False,
            mean_support=False,tight_guard=False,a=D('.093'),cut=D('.21'),
            rich_mean=False,mean_legacy=False,unorm=D('.74'),tight_gm=False,
            tight_prefix=False):
    a,c=D(a),D(cut)
    assert D('.090')<=a<c and D('.74')<=unorm<=D('.74130')
    floor=T.ln()*S/E-TINY
    z=a*S
    v=D('1e-5') if S<350 else D('1e-6')
    if S<300:
        mertens=D('.12')*z*(-z/2).exp()
        excluded=(S/D('.693')+3)/(z.exp()-2)
        v=max(v,mertens+excluded+TINY)
        if tight_guard:
            x=z.exp()
            v=max(mertens+1/(a*(x-1)),(1+mertens)*(1/(x-2)).exp()-1)+TINY
    div=2 if upper else 1
    scale=(1+v)/(2*div*a)
    top=int(D('.58')*S/step)
    assert S>=200 and E>=S and floor>0 and z>T.ln()
    assert up(c*S/step)+2*up(z/step)<top
    gm_intercept=D('.269')
    gm_cap=D('.269')
    tight_gm=tight_gm or tight_prefix
    if tight_gm:
        base_neg=D('.861') if S>=240 else D('.766')
        gm_intercept=D('.268750001')-base_neg/E
        gm_cap=max(D('.250001'),gm_intercept+TINY)
    capmult=gm_cap/D('.269')
    def raw_mult(excess):
        return max(D('.016'),gm_intercept+D('.5375')*excess/(S if excess>=0 else E))/D('.269')
    data=weights(True,True,True,False)
    if rich_mean:
        from r01_adaptive import DEN
        wheel_path=Path(__file__).resolve().parents[1]/'008'/'r01_wheel.tsv'
        for line in wheel_path.read_text().splitlines():
            k,ep,em,cp,cm=map(int,line.split())
            cap=D(k)*T.ln()/16+(D(165)/169).ln()+D('1e-30')
            data.append((cap,D(ep)/DEN,D(em)/DEN,D(4)*cp,D(4)*cm))
    menus=[]
    for sign in (False,True):
        choices=sorted(set((x,ep if sign else em,cp if sign else cm) for x,ep,em,cp,cm in data))
        keep=[]
        for x,err,cnt in choices:
            if not any(q<=err and n<=cnt for _,q,n in keep):
                keep.append((x,err,cnt))
        menus.append(keep)
    values=[[],[]]
    approximations=[[(index,float(cap),float(err),float(cnt))
                     for index,(cap,err,cnt) in enumerate(menu)] for menu in menus]
    if mean_support:
        from r01_meanprice import rows
        mean_rows=[[],list(rows())]
        if rich_mean:
            from r01_meanprice import two_rows,square_rows
            mean_rows[1].extend(two_rows());mean_rows[1].extend(square_rows())
        support_path=Path(__file__).with_name('r01_supportmean.tsv')
        if not mean_legacy and support_path.exists():
            raw=support_path.read_bytes()
            complete=raw.splitlines() if raw.endswith(b'\n') else raw.splitlines()[:-1]
            for line in complete:
                k,u,fu,d,fd=line.decode('ascii').split()
                cap=D(k)*T.ln()/16+(D(3)/25).ln()+D('1e-30')
                # Same actual fixed Rosser weight and proven main loss: only
                # replace its cardinality with a new support superset+moment.
                for x,ep,em,cp,cm in data:
                    if abs(x-cap)<D('1e-28'):
                        mean_rows[1].append((x,ep,D(u),D(fu)))
                        mean_rows[0].append((x,em,D(d),D(fd)))
        mean_rows=[sorted(set(menu)) for menu in mean_rows]
        mean_approx=[[(i,float(cap),float(err),float(cnt),float(f))
                      for i,(cap,err,cnt,f) in enumerate(menu)] for menu in mean_rows]
    for B in range(top+1):
        gap=min((D('.5')-B*step/S)*s for s in (S,E))-TINY
        if tight_prefix:
            nbound=int(B*step/floor)
            # Actual prefix qd consists entirely of distinct primes above T.
            # The upward label loses at most one unit per prime.  Keep a
            # directed lower bound on phi(qd) and hence phi(qde).
            phi_floor=((B-nbound)*step+nbound*(1-1/T).ln()-D('1e-28')).exp()
            neg=max(base_neg,D('1.0355')-D('5.3879')/phi_floor-D('1e-28'))
            gm_intercept=D('.268750001')-neg/E
            gm_cap=max(D('.250001'),gm_intercept+TINY)
            capmult=gm_cap/D('.269')
        gm=D('.269')*E**2*(-gap).exp()/(unorm*div)
        main=scale*(1+EPS)*z/floor*(1+2/S if upper else 1)
        for e in (0,1):
            direction=upper!=bool(e)
            def price(cap,err,cnt):
                multiplier=raw_mult(cap-gap)
                if unlimited:
                    multiplier=min(capmult,multiplier)
                return main*err+gm*cnt*multiplier
            soft=float(gap)
            main_f, gm_f, left_f, right_f=map(float,(main,gm,S,E))
            ic_f, capmult_f=map(float,(gm_intercept,capmult))
            kink=gap+(gm_cap-gm_intercept)*S/D('.5375')
            kink_f=float(kink)
            def forecast(row):
                _,cap,err,cnt=row
                excess=cap-soft
                mult=max(.016,ic_f+.5375*excess/(left_f if excess>=0 else right_f))/.269
                return main_f*err+gm_f*cnt*(min(capmult_f,mult) if unlimited else mult)
            eligible=(row for row in approximations[direction]
                      if unlimited or menus[direction][row[0]][0]<=gap+S/2)
            index=min(eligible,key=forecast)[0]
            value=price(*menus[direction][index])
            if mean_support and mean_rows[direction]:
                k0=raw_mult(-gap)
                k0f=float(k0)
                def mean_forecast(row):
                    _,cap,err,cnt,f=row
                    excess=cap-soft
                    k1=max(.016,ic_f+.5375*excess/(left_f if excess>=0 else right_f))/.269
                    mult=k0f+(k1-k0f)*f
                    if unlimited and not mean_legacy and 0<kink_f<cap:
                        mult=k0f+(capmult_f-k0f)*cap*f/kink_f
                    return main_f*err+gm_f*cnt*(min(capmult_f,mult) if unlimited else mult)
                candidate=min((row for row in mean_approx[direction] if unlimited or mean_rows[direction][row[0]][0]<=gap+S/2),
                              key=mean_forecast,default=None)
                if candidate is not None:
                    cap,err,cnt,f=mean_rows[direction][candidate[0]]
                    k1=raw_mult(cap-gap)
                    multiplier=k0+(k1-k0)*f
                    if unlimited and not mean_legacy and 0<kink<cap:
                        # Convex chord only up to m=sqrt(N), then the constant
                        # universal bound. Averaging its concave majorant is safe.
                        multiplier=k0+(capmult-k0)*cap*f/kink
                    if unlimited:multiplier=min(capmult,multiplier)
                    value=min(value,main*err+gm*cnt*multiplier)
            if medium_price is not None:
                value=min(value,medium_price(B,direction))
            values[e].append(up((value+TINY)*UNIT))
    for k in range(int(floor/step)+1,up(z/step)+1):
        left,right=max(floor,(k-1)*step),min(z,k*step)
        if right<=left:continue
        eps=EPS
        for p,h in ((5000000,'.000024261'),(3500000,'.000033310'),(2000000,'.000042861')):
            if left>D(p).ln()+TINY:
                eps=D(h)
                break
        mass=(right/left).ln()+(1+eps).ln()
        if left>=22:
            r=lambda t:D('.12')*t*(-t/2).exp()
            mass=min(mass,((right/left).ln()+r(left)+r(right))/(1-(-left).exp()))
        im=up((mass+TINY)*UNIT)
        fail=up((scale*(1+EPS)*z/left+TINY)*UNIT)
        out=[row[:] for row in values]
        for initial in (0,1):
            for B in range(top+1):
                nmax=(top-B)//k+1
                more=0
                for n in range(nmax,0,-1):
                    end=B+n*k
                    e=initial^(n%2)
                    tested=(e==int(upper))
                    if end>top:
                        # Only states preceded by a previous mandatory stop reach this sentinel.
                        more=fail if tested else 0
                        continue
                    d=UNIT*(n+1)
                    proceed=values[e][end]+(im*more+d-1)//d
                    if tested:
                        more=fail if end+k>top else min(fail,proceed)
                    else:
                        more=proceed
                out[initial][B]+=(im*more+UNIT-1)//UNIT
        values=out
    if return_state:return values[0],v
    if not upper:return (1-2*(-S).exp())*(1-v)/(2*a)-D(values[0][0])/UNIT-TINY
    total=D(0)
    for b in range(int(z/step)+1,up(c*S/step)+1):
        lo=max(z,(b-1)*step);hi=min(c*S,b*step)
        if hi>lo:
            mass=((hi/lo).ln()+D('.25')*lo*(-lo/2).exp())/(1-(-lo).exp())
            total+=(mass+TINY)*D(values[0][b])/UNIT
    baseline=((c/a).ln()+D('.25')*z*(-z/2).exp())/(1-(-z).exp())
    return total+(1+v)*baseline/(4*a)+TINY

if __name__=='__main__':
    S,E,step=map(D,argv[1:4])
    unlimited='--unlimited' in argv[4:]
    opts={'mean_support':any(x in argv[4:] for x in ('--mean-support','--mean-legacy','--rich-mean')),
          'tight_guard':'--tight-guard' in argv[4:], 'rich_mean':'--rich-mean' in argv[4:],
          'mean_legacy':'--mean-legacy' in argv[4:],
          'unorm':D('.74130') if '--tight-norm' in argv[4:] else D('.74'),
          'tight_gm':'--tight-gm' in argv[4:],
          'tight_prefix':'--tight-prefix' in argv[4:]}
    low=enclose(S,E,step,False,unlimited,**opts)
    if '--progress' in argv[4:]:print(S,E,'lower',low,flush=True)
    high=enclose(S,E,step,True,unlimited,**opts)
    print(S,E,'lower upper difference',low,high,low-high,flush=True)
