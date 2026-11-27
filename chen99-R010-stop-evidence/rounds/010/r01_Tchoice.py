"""Alternate medium-prime cutoff, using the same real Rosser weights/positive pricing."""
from math import isqrt
from decimal import Decimal as D,getcontext
from pathlib import Path
from functools import lru_cache
import r01_quickprice as Q
from r01_supportmean import enclose
import r01_packed as packed
import r06_large_gap as gap
from r01_qsum import price as abel
getcontext().prec=55
T=750000
EPS=D('.000080385') # Table in round 005 for T=750000.
LN=D(T).ln()
RESTRICTED=[]
TIGHTGM=False
REFINED_T=False
REFUND=False
USAGE=False
EXTRA_LEVELS=False
SMALL_SELB=False
NEW_T500=False
PREFIX_GM=False
EFFECTIVE_LOG=False
SNAPSHOT=None
A=D('.093')
BEND=D('.326')
PICKS={}
REFUNDS={(500000,750000):D('.970092611'),(500000,1500000):D('.922799444'),
         (750000,1500000):D('.951248812'),(1000000,1500000):D('.971467916')}
EXTRA_MOMENTS={}
EFFECTIVE_MOMENTS={}
RESTRICTED_MOMENTS={}

def configure(bound):
    global T,LN,EPS
    assert bound in (500000,750000,1000000,1500000)
    T=bound;LN=D(T).ln();EPS={500000:D('.000088070'),750000:D('.000080385'),1000000:D('.000080385'),1500000:D('.000047127')}[T]

@lru_cache(None)
def custom_weights(*args,**kwargs):
    if SNAPSHOT is not None:
        rows=tuple(tuple(map(D,row)) for row in SNAPSHOT['medium_weights'])
        moments={D(k):tuple(map(D,v)) for k,v in SNAPSHOT['support_moments'].items()}
        EXTRA_MOMENTS.update({D(k):tuple(map(D,v)) for k,v in SNAPSHOT.get('extra_support_moments',{}).items()})
        EFFECTIVE_MOMENTS.update({D(k):tuple(map(D,v)) for k,v in SNAPSHOT.get('effective_support_moments',{}).items()})
        return rows,moments
    local=Path(__file__).resolve().parent
    data=[];counts={}
    sources=[]
    if T<=750000:sources.append(750000)
    if T==500000 and NEW_T500:sources.append(500000)
    for source in sources:
        source_ln=D(source).ln();tag='T750' if source==750000 else 'T500'
        quality=(local/f'r01_{tag}_quality.tsv').read_text()
        support=(local/f'r01_{tag}_counts.tsv').read_text()
        if EXTRA_LEVELS and source==750000:
            quality+=(local/'r01_T750_quality_extra.tsv').read_text()
            support+=(local/'r01_T750_counts_extra.tsv').read_text()
        for line in quality.splitlines(keepends=True):
            if not line.endswith('\n'):continue
            fields=line.split();assert len(fields)==9 and fields[-2]=='/'
            t,first,k,J,K,ep,em=map(int,fields[:7]);d=int(fields[-1]);assert t==source and first==3
            # A restricted source weight retains its own actual D0 and cap.
            cap=D(k)*source_ln/16+(D(3)/25).ln()+D('1e-30')
            factor=REFUNDS.get((T,source),D(1)) if REFUND else D(1)
            data.append((source,k,cap,D(ep)/d*factor,D(em)/d*factor))
        for line in support.splitlines(keepends=True):
            if not line.endswith('\n'):continue
            k,u,fu,l,fl=line.split();counts[(source,int(k))]=tuple(map(D,(u,fu,l,fl)))
    newer={}
    if REFINED_T and T<=750000:
        for line in (local/'r01_T750_counts32.tsv').read_text().splitlines(keepends=True):
            if not line.endswith('\n'):continue
            k,u,fu,l,fl=line.split();newer[(750000,int(k))]=tuple(map(D,(u,fu,l,fl)))
    eff={}
    effpath=local/'r01_T750_counts_effective.tsv'
    if EFFECTIVE_LOG and T<=750000 and effpath.exists():
        for line in effpath.read_text().splitlines(keepends=True):
            if not line.endswith('\n'):continue
            k,u,fu,l,fl=line.split();eff[(750000,int(k))]=tuple(map(D,(u,fu,l,fl)))
    rows=[];moments={}
    for source,k,cap,ep,em in data:
        if (source,k) not in counts:continue
        C,fu,M,fl=counts[(source,k)]
        rows.append((cap,ep,em,C,M));moments[cap]=(C,fu,M,fl)
        if (source,k) in newer:
            Cp,fp,Cm,fm=newer[(source,k)]
            rows.append((cap,ep,em,Cp,Cm));EXTRA_MOMENTS[cap]=(Cp,fp,Cm,fm)
        if (source,k) in eff:
            Cp,fp,Cm,fm=eff[(source,k)]
            rows.append((cap,ep,em,Cp,Cm));EFFECTIVE_MOMENTS[cap]=(Cp,fp,Cm,fm)
    rows.extend(RESTRICTED);moments.update(RESTRICTED_MOMENTS)
    assert rows
    flags=bytearray([1])*(T+1)
    for p in range(2,isqrt(T)+1):
        if flags[p]:flags[p*p::p]=bytes((T-p*p)//p+1)
    unit=1<<85;v=unit
    for p in range(3,T+1,2):
        if flags[p]: v=(v*(p-1)+p-3)//(p-2)
    inv=D(v)/unit
    rows.append((D(0),inv-1+D('1e-35'),D(1),D(1),D(0)))
    logw=D(0);V=D(1);j=0
    for p in range(3,1001,2):
        if not flags[p]:continue
        logw+=D(p).ln();V*=D(p-2)/(p-1);j+=1
        if logw>D(93):break
        rows.append((logw+D('1e-30'),inv*V-1+D('1e-35'),D(1),D(1<<j),D(0)))
    return tuple(rows),moments

def weights(*args,**kwargs):return custom_weights()[0]

@lru_cache(None)
def options(upper):
    rows,moments=custom_weights();menus=Q.joint0(rows)
    w=[(*v,D(1)) for v in menus[upper]]
    for cap,ep,em,C,M in rows:
        if cap in moments:
            Cp,fp,Cm,fm=moments[cap]
            w.append((cap,ep,Cp,fp) if upper else (cap,em,Cm,fm))
        if cap in EXTRA_MOMENTS:
            Cp,fp,Cm,fm=EXTRA_MOMENTS[cap]
            w.append((cap,ep,Cp,fp) if upper else (cap,em,Cm,fm))
        if EFFECTIVE_LOG and cap in EFFECTIVE_MOMENTS:
            Cp,fp,Cm,fm=EFFECTIVE_MOMENTS[cap]
            w.append((cap,ep,Cp,fp) if upper else (cap,em,Cm,fm))
    if upper:
        w.extend(Q.mean.rows());w.extend(Q.mean.two_rows());w.extend(Q.mean.square_rows())
        if SMALL_SELB:
            from r01_selberg_medium import rows as selb
            inv=1+next(ep for cap,ep,*_ in custom_weights()[0] if cap==0)
            w.extend(selb(inv))
    return [(v,tuple(map(float,v))) for v in w]

def install(restrict=False):
    if restrict:
        # Retain the *actual* larger-cutoff fixed Rosser weights and old
        # support, restricted to p<=750000. Positive first-failure bounds are
        # monotone under taking subsets; the old D0 is NOT rescaled.
        oldln=Q.joint.LN
        oldpath=Path(__file__).resolve().parents[1]/'008'
        ks=set()
        for nm in ('r01_counts.tsv','r01_dense.tsv'):
            ks.update(int(line.split()[0]) for line in (oldpath/nm).read_text().splitlines())
        old_caps={D(k)*oldln/16+(D(3)/25).ln()+D('1e-30') for k in ks}
        for row in Q.joint.weights(True,True,False):
            if row[0] in old_caps:
                cap,ep,em,C,M=row
                factor=REFUNDS.get((T,1500000),D(1)) if REFUND else D(1)
                RESTRICTED.append((cap,ep*factor,em*factor,C,M))
        for line in Path(__file__).with_name('r01_supportmean.tsv').read_text().splitlines(keepends=True):
            if not line.endswith('\n'):continue
            k,C,fu,M,fl=line.split();cap=D(k)*oldln/16+(D(3)/25).ln()+D('1e-30')
            if cap in old_caps:RESTRICTED_MOMENTS[cap]=tuple(map(D,(C,fu,M,fl)))
    Q.joint.LN=Q.reverse.LN=packed.LN=LN
    Q.EPS=Q.reverse.EPS=packed.EPS=gap.EPS=EPS
    gap.T=D(T)
    Q.joint.weights=Q.reverse.weights=Q.mean.weights=weights
    Q.options=options
    Q.mean.EFFECTIVE_LOG=EFFECTIVE_LOG
    # budget(..., optimizer=...) returns only selected_main/AP; its unused
    # old eta accumulator is not part of this choice.
    packed.eta=lambda cap,upper:D(0)
    Q.CAPGM=Q.UNLIMITED=Q.KINK=True;Q.NORM=D('.74130')

def run(S,S1,step):
    a,c=D('.093'),D('.21');v=Q.joint.endpoint_guard(S,D('1e-9'))
    # Real fixed Rosser weights; this script reprices their split at T=750000.
    q=abel(gap.profile(S,S1,a,D('.492'),step,True),a,c,S,step)
    low=gap.profile(S,S1,a,D('.496'),step,False)[0]
    z=a*S;qmass=((c/a).ln()+D('.25')*z*(-z/2).exp())/(1-(-z).exp())
    gross=((1-2*(-S).exp())*(1-v)*(1-low)/2-(1+v)*(q+qmass)/4)/a-D('1e-25')
    print('T',T,'gap',q,low,'gross>',gross,flush=True)
    costs=dict(Q.costs(S,S1,step))
    print(costs,'net>',gross-sum(costs.values()),flush=True)


@lru_cache(None)
def dynamic_price(S,E,step,B,upper,medupper):
    a=A;w=a*S;x=w.exp();d=D('.12')*w*(-w/2).exp()
    v=max(d+1/(a*(x-1)),(1+d)*(1/(x-2)).exp()-1)+D('1e-24')
    h=min((D('.5')-B*step/S)*s for s in (S,E))-D('1e-30')
    div=2 if upper else 1
    floor=LN*S/E-D('1e-30')
    main=(1+v)/(2*div*a)*(1+EPS)*a*S/floor*(1+2/S if upper else 1)
    gm=D('.269')*E**2*(-h).exp()/(D('.74130')*div)
    intercept=D('.269');absolute=D('.269')
    if TIGHTGM:
        assert S>=200
        neg=D('.861') if S>=240 else D('.766')
        if PREFIX_GM:
            n=int(B*step/floor+D('1e-25'))
            lower=max((B-n)*step,B*step/(1+step/floor))-D('1e-25')
            logphi=max(D(0),lower+n*(1-D(1)/T).ln()-D('1e-25'))
            neg=max(neg,D('1.0355')-D('5.3879')*(-logphi).exp()-D('1e-12'))
        intercept=D('.268750001')-neg/E
        absolute=max(D('.250001'),intercept+D('1e-30'))
    ratio=absolute/D('.269')
    kink=h+(absolute-intercept)*S/D('.5375')
    sh,sS,sE,mf,gf,ic,rc,kc=map(float,(h,S,E,main,gm,intercept,ratio,kink))
    def kf(x):return max(.016,ic+.5375*max((x-sh)/sS,(x-sh)/sE))/.269
    k0f=kf(0)
    def approx(row):
        c,e,n,f=row[1]
        p=k0f+(kf(c)-k0f)*f
        if 0<kc<c:p=min(p,k0f+(rc-k0f)*c*f/kc)
        return mf*e+gf*n*min(rc,p)
    cap,err,C,f=min(options(medupper),key=approx)[0]
    if USAGE:PICKS[(S,E,step,upper,medupper,B)]=cap
    def kd(s):
        d=s-h
        return max(D('.016'),intercept+D('.5375')*d/(S if d>=0 else E))/D('.269')
    k0,k1=kd(D(0)),kd(cap)
    p=k0+(k1-k0)*f
    if 0<kink<cap:p=min(p,k0+(ratio-k0)*cap*f/kink)
    return main*err+gm*C*min(ratio,p)+D('1e-20')

def stop(S,E,step,full=False,export=None,terminal_export=None):
    import r10_stopping as ST
    getcontext().prec=50
    ST.T=D(T);ST.EPS=EPS;ST.weights=weights
    a,c=A,D('.21')
    # Explicit endpoint guard may differ by only TINY from the callback's pad;
    # for S<275, both use exactly the same dynamic formula.
    assert S<275
    opts={'unlimited':True,'tight_guard':True,'return_state':True,'unorm':D('.74130'),'tight_gm':TIGHTGM,'a':a}
    L,v=ST.enclose(S,E,step,False,
                  medium_price=lambda B,m:dynamic_price(S,E,step,B,False,m),**opts)
    lower=(1-2*(-S).exp())*(1-v)/(2*a)-D(L[0])/ST.UNIT-D('1e-20')
    print('T',T,'lower>',lower,flush=True)
    state,v=ST.enclose(S,E,step,True,
                  medium_price=lambda B,m:dynamic_price(S,E,step,B,True,m),**opts)
    if export is not None:
        import json
        info={'T':T,'eps':str(EPS),'S':str(S),'E':str(E),'step':str(step),'a':str(a),'b':str(BEND),
              'guard':str(v),'unit':ST.UNIT,'lower':str(lower),'state':state,
              'restricted-old':bool(RESTRICTED),'tight-gm':TIGHTGM,'tail-refund':REFUND,'small-selberg':SMALL_SELB,'prefix-gm':PREFIX_GM,'effective-log':EFFECTIVE_LOG,
              'medium_weights':[[str(x) for x in row] for row in custom_weights()[0]],
              'support_moments':{str(k):[str(x) for x in v] for k,v in custom_weights()[1].items()},
              'extra_support_moments':{str(k):[str(x) for x in v] for k,v in EXTRA_MOMENTS.items()},
              'effective_support_moments':{str(k):[str(x) for x in v] for k,v in EFFECTIVE_MOMENTS.items()}}
        target=Path(export);temp=target.with_suffix(target.suffix+'.tmp')
        temp.write_text(json.dumps(info,separators=(',',':'))+'\n');temp.replace(target)
    if terminal_export:terminals(S,E,step,terminal_export)
    P=[(1+v)/(4*a)+D(w)/ST.UNIT for w in state]
    small=abel(P,a,c,S,step)
    print('T',T,'small q<',small,'small q net>',lower-small,flush=True)
    if USAGE:
        from collections import Counter
        caps={D(k)*D(750000).ln()/16+(D(3)/25).ln()+D('1e-30'):k for k in range(32,85,4)}
        counts=Counter()
        for (s,e,dx,outer,med,B),cap in PICKS.items():
            if (s,e,dx)!=(S,E,step) or B*step>D('.50')*S:continue
            tag=next((k for p,k in caps.items() if abs(p-cap)<D('1e-25')),None)
            if tag is not None:counts[tag]+=1
        print('new fixed levels selected',sorted(counts.items()),flush=True)
    if full:
        from r04_ordinary import total
        from r06_jointq import tree_cell,up
        from r10_subset import mask_params
        left=D('.18');end=BEND;bounds=[left+(c-left)*i/24 for i in range(24)]
        bounds.extend(c+(end-c)*i/48 for i in range(49))
        cells=total(S,E,(mask_params(up(E),24),),True,boundaries=bounds,
                    return_cells=True,unorm=D('.74130'),a=a,b=BEND)
        Aq=tree_cell(S,a,left,step,state,v,True,a)
        for l,r,sel,_ in cells:Aq+=min(sel,tree_cell(S,l,r,step,state,v,True,a))
        print('T',T,'all Aq<',Aq+D('1e-14'),'ordinary net>',lower-Aq-D('1e-14'),flush=True)

def terminals(S,E,step,output):
    from decimal import ROUND_CEILING
    import json
    getcontext().prec=50
    a=A;w=a*S;x=w.exp();d=D('.12')*w*(-w/2).exp()
    v=max(d+1/(a*(x-1)),(1+d)*(1/(x-2)).exp()-1)+D('1e-24')
    top=int(D('.58')*S/step);unit=1<<58
    info={'T':T,'eps':str(EPS),'S':str(S),'E':str(E),'a':str(a),'step':str(step),
          'guard':str(v),'unit':unit,'top':top,'prefix-gm':PREFIX_GM,'effective-log':EFFECTIVE_LOG,
          'tail-refund':REFUND,'tight-gm':TIGHTGM}
    for upper,field in ((False,'lower_values'),(True,'upper_values')):
        arr=[[],[]]
        for e in (0,1):
            direction=upper!=bool(e)
            for B in range(top+1):
                val=dynamic_price(S,E,step,B,upper,direction)
                arr[e].append(int(((val+D('1e-30'))*unit).to_integral_value(rounding=ROUND_CEILING)))
        info[field]=arr
    info['medium_weights']=[[str(x) for x in row] for row in custom_weights()[0]]
    info['support_moments']={str(k):[str(x) for x in v] for k,v in custom_weights()[1].items()}
    info['extra_support_moments']={str(k):[str(x) for x in v] for k,v in EXTRA_MOMENTS.items()}
    info['effective_support_moments']={str(k):[str(x) for x in v] for k,v in EFFECTIVE_MOMENTS.items()}
    target=Path(output);temp=target.with_suffix(target.suffix+'.tmp')
    temp.write_text(json.dumps(info,separators=(',',':'))+'\n');temp.replace(target)
    print('terminal T',T,'box',S,E,'step',step,'top',top,'file',target,flush=True)

if __name__=='__main__':
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'009'))
    if '--cut' in sys.argv:configure(int(sys.argv[sys.argv.index('--cut')+1]))
    if '--loose-eps' in sys.argv and T==500000:EPS=D('.000168195')
    TIGHTGM='--tight-gm' in sys.argv
    REFINED_T='--refined-T' in sys.argv
    REFUND='--refund' in sys.argv
    EXTRA_LEVELS='--extra-levels' in sys.argv
    SMALL_SELB='--small-selberg' in sys.argv
    NEW_T500='--new-T500' in sys.argv
    PREFIX_GM='--prefix-gm' in sys.argv
    EFFECTIVE_LOG='--effective-log' in sys.argv
    if '--a' in sys.argv:A=D(sys.argv[sys.argv.index('--a')+1])
    if '--b' in sys.argv:BEND=D(sys.argv[sys.argv.index('--b')+1])
    assert A==D('.093') or '--stop' in sys.argv or '--terminal-state' in sys.argv
    USAGE='--usage' in sys.argv
    if '--snapshot' in sys.argv:
        import json
        SNAPSHOT=json.loads(Path(sys.argv[sys.argv.index('--snapshot')+1]).read_text())
        assert 'medium_weights' in SNAPSHOT
        configure(int(SNAPSHOT['T']));A=D(SNAPSHOT['a']);BEND=D(SNAPSHOT['b'])
        EPS=D(SNAPSHOT.get('eps','.000168195' if T==500000 else '.000080385'))
        TIGHTGM=bool(SNAPSHOT.get('tight-gm',False));REFUND=bool(SNAPSHOT.get('tail-refund',False))
        SMALL_SELB=bool(SNAPSHOT.get('small-selberg',False)) or '--small-selberg' in sys.argv
        PREFIX_GM=bool(SNAPSHOT.get('prefix-gm',False)) or '--prefix-gm' in sys.argv
        EFFECTIVE_LOG=bool(SNAPSHOT.get('effective-log',False)) or '--effective-log' in sys.argv
        assert tuple(map(D,sys.argv[1:4]))==(D(SNAPSHOT['S']),D(SNAPSHOT['E']),D(SNAPSHOT['step']))
    assert not TIGHTGM or '--stop' in sys.argv or '--terminal-state' in sys.argv
    assert not PREFIX_GM or TIGHTGM
    install(SNAPSHOT is None and '--restricted-old' in sys.argv);S,S1,step=map(D,sys.argv[1:4])
    output=sys.argv[sys.argv.index('--export-state')+1] if '--export-state' in sys.argv else None
    if '--terminal-state' in sys.argv:terminals(S,S1,step,sys.argv[sys.argv.index('--terminal-state')+1])
    elif '--stop' in sys.argv:
        terminal=sys.argv[sys.argv.index('--alongside-terminal')+1] if '--alongside-terminal' in sys.argv else None
        stop(S,S1,step,'--full' in sys.argv,output,terminal)
    else:run(S,S1,step)
