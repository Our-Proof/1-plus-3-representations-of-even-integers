"""Choose a finite envelope per actual packed prefix to price mass and AP jointly."""
from decimal import Decimal as D
from functools import lru_cache
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'007'))
from r01_packed import budget
from r01_adaptive import LN,DEN,finite_choices

def endpoint_guard(S,high):
    if S<275:
        a=D('.093')
        assert a*S>LN
        w=a*S;x=w.exp()
        delta=D('.12')*w*(-w/2).exp()
        return max(delta+1/(a*(x-1)),(1+delta)*(1/(x-2)).exp()-1)+D('1e-24')
    return D('1e-5') if S<350 else D('1e-6') if S<380 else D('1e-7') if S<500 else high

def level_floors(S,S1,t):
    A=D('.5')-t
    base=min(A*S,A*S1)+LN
    if A>=2/S:
        at=S
    elif A<=2/S1:
        at=S1
    else:
        at=2/A
    return base, A*at-2*at.ln()+LN

def gm_multiplier(excess,lo,hi,signed):
    if not signed:
        return 1+2*max(D(0),excess)/lo
    ep=excess/(lo if excess>=0 else hi)
    return max(D('.016'),D('.269')+D('.5375')*ep)/D('.269')

def weights(allcounts=False,dense=False,bonf=False,poly=False):
    counts={}
    if allcounts:
        for line in Path(__file__).with_name("r01_counts.tsv").read_text().splitlines():
            k,plus,minus=map(int,line.split())
            cap=D(k)*LN/16+(D(3)/25).ln()+D("1e-30")
            counts[cap]=(D(plus),D(minus))
        assert len(counts)==11
    # Exact upper wheel starts empty, and adds one prime in each successive row.
    smallwheel=0
    W=[]
    for cap,a,b in finite_choices():
        count=min(cap,D('14.483')+D('.75')*cap).exp()*(1+D('1e-28'))
        upper=lower=count
        if b==1:
            upper=D(1<<smallwheel);lower=D(0)
            smallwheel+=1
        elif a==D(1451170582902130)/DEN:
            upper=D(42903300784599412480693)
            lower=D(64207011588780900912692)
        if cap in counts:
            u,l=counts[cap]
            upper=min(u,upper); lower=min(l,lower)
        W.append((cap,a,b,upper,lower))
    if dense:
        for line in Path(__file__).with_name("r01_dense.tsv").read_text().splitlines():
            k,ep,em,upper,lower=map(int,line.split())
            cap=D(k)*LN/16+(D(3)/25).ln()+D("1e-30")
            W.append((cap,D(ep)/DEN,D(em)/DEN,D(upper),D(lower)))
    if bonf or poly:
        from r01_bonf import alternatives
        inv_product=1+next(ep for cap,ep,_,_,_ in W if cap==0)
        W.extend(alternatives(inv_product))
        if poly:
            from r01_polynomial import alternatives as polys
            W.extend(polys(inv_product))
            from r01_twoblocks import alternatives as two_windows
            W.extend(two_windows(inv_product))
    return W

def support_menus(rows):
    menus={}
    for upper in (False,True):
        selected=[]
        for cap,err,count in sorted(set((r[0],r[1] if upper else r[2],r[3] if upper else r[4]) for r in rows)):
            if not any(e<=err and n<=count for _,e,n in selected):
                selected.append((cap,err,count))
        menus[upper]=selected
    return menus

def certify(lo,hi,a=D('.093'),c=D('.22'),step=D('.5'),allcounts=False,triangle=False,t1=D('.474'),t2=D('.474'),qstart=None,upper_only=False,lower_only=False,ap_constant=None,dense=False,wide=False,signed=False,bonf=False,poly=False,extra_price=None):
    menus=support_menus(weights(allcounts,dense,bonf,poly))
    allcost=[]
    assert not signed or wide
    assert not (upper_only and lower_only)
    sides=(True,) if upper_only else (False,) if lower_only else (False,True)
    for upper in sides:
        t=t2 if upper else t1
        base,base2=level_floors(lo,hi,t)
        assert base>0
        ext=((a if qstart is None else qstart)*lo,c*lo) if upper else None
        den=2 if upper else 1
        guard=endpoint_guard(lo,D('1e-9'))
        first=(1+guard)*(1+2/lo if upper else 1)/(den*a)
        if triangle: first/=2
        K=ap_constant if ap_constant is not None else (D('.281') if triangle else D('1.675'))
        co=K/(D('.74')*den)
        if wide: assert triangle and K==D('.269') and lo*D('.093')>LN and a>=D('.093')
        @lru_cache(None)
        def price(B,medupper,norm):
            x=D('.5')-B*step/lo
            hard=max(min(x*lo,x*hi),base)-D('1e-26')
            netexp=max(min(x*lo,x*hi)-2*hi.ln(),
                       base2)-D('1e-26')
            mult=co*(-netexp).exp()
            best=None
            for cap,err,count in menus[medupper]:
                if cap>hard+(lo/2 if wide else 0):continue
                m=first*norm*err
                p=mult*count*(gm_multiplier(cap-hard,lo,hi,signed) if wide else 1)
                if best is None or m+p<best[0]:
                    best=(m+p,m,p)
            if extra_price is not None:
                alt=extra_price(B,medupper)
                if alt<best[0]:
                    # The additional oracle prices both costs as one number.
                    return alt,D(0)
            return best[1:]
        allcost.extend(budget(a*lo,t*lo,lo/2,upper,step=step,
            guaranteed=base-D('1e-25'),qrange=ext,L=lo,
            scale_band=(lo,hi,D(0)),optimizer=price))
    return allcost

if __name__=='__main__':
    from argparse import ArgumentParser
    p=ArgumentParser()
    p.add_argument('edges',nargs='+',type=int)
    p.add_argument('--all-counts',action='store_true')
    p.add_argument('--triangle',action='store_true')
    p.add_argument('--t2',type=D,default=D('.474'))
    p.add_argument('--t1',type=D,default=D('.474'))
    p.add_argument('--qstart',type=D)
    p.add_argument('--a',type=D,default=D('.093'))
    p.add_argument('--step',type=D,default=D('.5'))
    p.add_argument('--c',type=D,default=D('.22'))
    p.add_argument('--upper-only',action='store_true')
    a=p.parse_args()
    for lo,hi in zip(a.edges,a.edges[1:]):
        v=certify(D(lo),D(hi),allcounts=a.all_counts,triangle=a.triangle,t1=a.t1,t2=a.t2,qstart=a.qstart,c=a.c,upper_only=a.upper_only,a=a.a,step=a.step)
        print(lo,hi,*v,'total',sum(v),flush=True)
