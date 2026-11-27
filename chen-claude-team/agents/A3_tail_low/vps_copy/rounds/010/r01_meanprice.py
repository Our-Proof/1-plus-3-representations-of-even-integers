"""Finite wheel/Bonferroni AP price with log-support moments, no exponent enumeration."""
from functools import lru_cache
from math import comb,isqrt
from r01_nested import D,upper_table,abel_q_price
from r01_jointcost import LN,weights,level_floors,gm_multiplier,endpoint_guard,certify
from r01_adaptive import EPS

@lru_cache(None)
def logp(p):return D(p).ln()

EFFECTIVE_LOG=False
@lru_cache(None)
def elogp(p):
    if not EFFECTIVE_LOG:return logp(p)
    return D(p-2)/D(p-1)*logp(p)+D('1e-40')

@lru_cache(None)
def rows():
    # All true support is included.  Each coefficient is +/-1 before deletion.
    bound=5000
    ps=[p for p in range(3,bound,2) if all(p%d for d in range(3,isqrt(p)+1,2))]
    inv=1+next(e for cap,e,*_ in weights(True,True,True) if cap==0)
    snaps={4,6,9,13,18,25,35,50,70,100,145,210,300,450,600}
    H=D(0);Heff=D(0);V=D(1);out=[]
    for j,p0 in enumerate(ps):
        if H>93: break
        cap=H+D('1e-25');err=max(D(0),inv*V-1)+D('1e-25')
        out.append((cap,err,1<<j,min(D(1),Heff/(2*cap)+D('1e-25')) if EFFECTIVE_LOG else D('.5')))
        if j<=10:
            E=[D(1)]+[D(0)]*6;W=D(0)
            for n,p in enumerate(ps[j:j+max(snaps)],1):
                W+=elogp(p)
                for i in range(min(6,n),0,-1): E[i]+=E[i-1]/(p-1)
                if n not in snaps: continue
                for r in (2,4,6):
                    if r>=n:continue
                    B=sum(v if i%2==0 else -v for i,v in enumerate(E[:r+1]))
                    e=max(D(0),inv*V*B-1)+D('1e-25')
                    C=sum(comb(n,i) for i in range(r+1))
                    cap=H+sum(logp(v) for v in ps[j+n-r:j+n])+D('1e-25')
                    mean=Heff/2+W*sum(comb(n-1,i-1) for i in range(1,r+1))/C
                    out.append((cap,e,(1<<j)*C,min(D(1),(mean+D('1e-24'))/cap)))
        H+=logp(p0);Heff+=elogp(p0);V*=D(p0-2)/(p0-1)
    # Domination when total count and first moment are both smaller.
    keep=[]
    for cap,err,C,f in sorted(set(out)):
        if any(e<=err and n<=C and n*g/k<=C*f/cap and n*g<=C*f
               for k,e,n,g in keep):continue
        keep.append((cap,err,C,f))
    return keep

@lru_cache(None)
def quote(S,S1,a,t,step,B,outer_upper,medupper):
    if not medupper:return D('1e20')
    base,base2=level_floors(S,S1,t)
    x=D('.5')-B*step/S
    hard=max(min(x*S,x*S1),base)-D('1e-26')
    net=max(min(x*S,x*S1)-2*S1.ln(),base2)-D('1e-26')
    den=2 if outer_upper else 1
    scale=(1+EPS)*a*S1/LN
    v=endpoint_guard(S,D('1e-9'))
    main=(1+v)*(1+2/S if outer_upper else 1)*scale/(2*den*a)
    ap=D('.269')/(D('.74')*den)*(-net).exp()
    k0=gm_multiplier(-hard,S,S1,True)
    return min(main*e+ap*C*(k0+(gm_multiplier(cap-hard,S,S1,True)-k0)*f)
               for cap,e,C,f in rows() if cap<=hard+S/2)+D('1e-22')

if __name__=='__main__':
    import sys
    S,S1,step=map(D,sys.argv[1:4]);a,c=D('.093'),D('.21')
    print('menu',len(rows()),flush=True)
    P=upper_table(S,S1,a,D('.492'),step,True,D('.269'),True,True,True,True,True,False,
        lambda B,M:quote(S,S1,a,D('.492'),step,B,True,M))
    print('upper',abel_q_price(P,a,c,S,step),flush=True)
    v=certify(S,S1,a=a,triangle=True,allcounts=True,step=step,t1=D('.496'),
        lower_only=True,ap_constant=D('.269'),dense=True,wide=True,signed=True,bonf=True,
        extra_price=lambda B,M:quote(S,S1,a,D('.496'),step,B,False,M))
    print('lower',sum(v)+D('1e-20'),flush=True)

@lru_cache(None)
def two_rows():
    """Two disjoint positive windows, with log mean additive on Cartesian support."""
    ps=[p for p in range(3,5000,2) if all(p%d for d in range(3,isqrt(p)+1,2))]
    inv=1+next(e for cap,e,*_ in weights(True,True,True) if cap==0)
    @lru_cache(None)
    def window(start,n,r):
        p=ps[start:start+n];E=[D(1)]+[D(0)]*r
        for z in p:
            for i in range(r,0,-1):E[i]+=E[i-1]/(z-1)
        val=sum(e if i%2==0 else -e for i,e in enumerate(E))
        cap=sum(logp(z) for z in p[-r:])
        C=sum(comb(n,i) for i in range(r+1))
        W=sum(elogp(z) for z in p)
        mean=W*sum(comb(n-1,i-1) for i in range(1,r+1))/C
        return val,cap,C,mean
    H=D(0);Heff=D(0);V=D(1);out=[]
    for j in range(9):
        for l in (4,7,12,20,32,55):
            for r in (5,9,15,25,40,65,100,150,250,420):
                for d1,d2 in ((2,2),(2,4),(4,2)):
                    v1,c1,n1,m1=window(j,l,d1)
                    v2,c2,n2,m2=window(j+l,r,d2)
                    cap=H+c1+c2+D('1e-25');err=max(D(0),inv*V*v1*v2-1)+D('1e-25')
                    f=min(D(1),(Heff/2+m1+m2+D('1e-24'))/cap)
                    out.append((cap,err,(1<<j)*n1*n2,f))
        p=ps[j];H+=logp(p);Heff+=elogp(p);V*=D(p-2)/(p-1)
    # No need to keep the whole family if absolute count, error, support,
    # and absolute first log moment are all dominated by another actual row.
    keep=[]
    for c,e,n,f in sorted(set(out)):
        if any(x<=e and M<=n and k*M*g<=c*n*f for k,x,M,g in keep):continue
        keep.append((c,e,n,f))
    return keep

@lru_cache(None)
def square_rows():
    """Earlier positive square window with its coefficient-absolute log moment."""
    ps=[p for p in range(3,4000,2) if all(p%d for d in range(3,isqrt(p)+1,2))]
    inv=1+next(e for cap,e,*_ in weights(True,True,True) if cap==0)
    lengths={3,5,8,13,21,32,48,70,100,150,220,320,450}
    hlog=D(0);heff=D(0);V=D(1);out=[]
    for j in range(13):
        H=B1=B2=L1=L2=D(0)
        for n,p in enumerate(ps[j:j+max(lengths)],1):
            h=1/D(p-2);b=1+h;lp=elogp(p)
            H+=h;B1+=b;B2+=b*b;L1+=b*lp;L2+=b*b*lp
            if n not in lengths:continue
            cap=hlog+logp(p)+logp(ps[j+n-2])+D('1e-25')
            for theta in (D('.5'),D('.75'),D('.9'),D(1)):
                t=theta/(1+H);C=t*B1
                mass=1-(2*theta-theta**2)*H/(1+H)
                err=max(D(0),inv*V*mass-1)+D('1e-25')
                M=1+2*C+C*C-2*t*t*B2
                W=2*(1+C)*t*L1-3*t*t*L2
                norm=(1<<j)*(M+D('1e-25'))
                # M before its outward pad is the true total coefficient norm.
                f=min(D(1),(heff/2+W/M+D('1e-24'))/cap)
                out.append((cap,err,norm,f))
        p=ps[j];hlog+=logp(p);heff+=elogp(p);V*=D(p-2)/(p-1)
    keep=[]
    for c,e,n,f in sorted(set(out)):
        if any(x<=e and M<=n and k*M*g<=c*n*f for k,x,M,g in keep):continue
        keep.append((c,e,n,f))
    return keep
