"""Directed coefficients and cyclotomic discriminants for the tapered sieve."""
from decimal import Decimal as D, localcontext
from pathlib import Path
from math import ceil
from r05_trapezoid import A, B, primes
import json
import sys


def parameters(T, cutoff, split=None):
    with localcontext() as ctx:
        ctx.prec=60
        t=D(T)
        # pi > 3.14159; all coefficients are upper bounds for T>=16.
        pi=D('3.14159')
        ell=(t/(2*pi)).ln()+D('1e-35')
        root=(D(B)*t/(t+2)).sqrt()+D('1e-35')
        a=ell/pi+D('1.704')+D('1.858')/t
        b=ell**2/(2*pi)+(2/pi+D('1.858')/t)*ell-D('1.633')+D('7.729')/t
        c=D('7.834')+D('3.779')/t
        denominator=D(43)
        if split is not None:
            # For a small zero use the integral of (x+v)^rho/rho directly.
            # Lemmas 3.12,3.13 combine the low sum and the tail.
            y=D(split)
            delta=2/t
            alpha=2*((1+delta)**D('1.5')-1)/(3*delta)
            beta=((1+delta)**D('1.5')+1)/delta
            ell=(y/(2*pi)).ln()+D('1e-35')
            k=(beta-2*pi*alpha)/y+D('1e-35')
            assert k>0 and y>=7
            a=alpha*(ell/pi+D('1.067')+2/y)+k*(1/pi+D('.920')/y)+D('1e-30')
            b=alpha*(ell**2/(2*pi)+2/y*(ell+1)-D('1.633')-D('.460')/y+D('1.446')/y**2)+k*((1/pi+D('.920')/y)*ell+1/pi+D('5.220')/y)+D('1e-30')
            c=alpha*D('7.834')+k*D('1.186')/y+D('1e-30')
            denominator=D('42.84')
            assert D(B).ln()<denominator-D('1e-30')
        # If b<0 the upper multiplier for sqrt(x) is inappropriate.
        root_for_b=root if b>=0 else (D(A-2)*t/(t+2)).sqrt()-D('1e-35')
        # 1000 spare units dominate nonzero terms and ramification.
        plain=ceil(root_for_b*b/denominator)+1000
        deg=ceil(root*c/denominator)+1
        slope=ceil(root*a/(denominator*1000))+1
        mass=(A-2)*(T+1)*100//(int(100*denominator)*(T+2))
        ps=primes(cutoff)
        bounds=[]
        for p in ps:
            u=D(p).ln()+D('1e-35')
            bounds.append((p,ceil(1000*u),ceil(1000*u*(p-2)/(p-1))))
        span=int(1000*(D(B).ln()-D('1e-35')))
    return dict(T=T,mass=str(mass),plain=plain,degree=deg,slope=slope,
                span=span,primes=bounds)


def integer_replay(profile, known, cutoff, anchor=1):
    rows=[(q,l,c) for q,l,c in profile['primes'] if q not in known and q!=anchor]
    J=int(profile['mass'])
    slope=profile['slope']
    C,K=profile['plain'],profile['degree']
    span=profile['span']
    lo=[(int(n),c,s) for n,c,s in profile.get('low',[])]
    hi=[(int(n),c,s) for n,c,s in profile.get('high',[])]

    def lowraw(f,disc):
        return max(n//f-c-s*disc for n,c,s in lo) if lo else (J-K)//f-C-slope*disc

    def upraw(f,disc):
        return min((n+f-1)//f+c+s*disc for n,c,s in hi) if hi else (J+K+f-1)//f+C+slope*disc

    def visit(d,f,logs,disc,omega,end,is_lower):
        if is_lower:
            v=lowraw(f,disc)
        else:
            v=min(upraw(f,disc),B//d+1)
            if logs<span:
                powers=2_000_000+2**omega*(2_003_000_000//d+1)
                v=min(v,2000*B//(f*(span-logs))+1+powers)
        for i in range(end):
            if is_lower and v<=0:
                return 0
            p,l,c=rows[i]
            nf,nb=f*(p-1),disc+c
            if not is_lower and lowraw(nf,nb)<=0:
                break
            assert d*p<2**60
            v-=visit(d*p,nf,logs+l,nb,omega+1,i,not is_lower)
        return max(v,0)

    f,log_anchor,disc_anchor,omega=1,0,0,0
    if anchor!=1:
        _,log_anchor,disc_anchor=next(r for r in profile['primes'] if r[0]==anchor)
        f,omega=anchor-1,1
    return max(0,visit(anchor,f,log_anchor,disc_anchor,omega,len(rows),True)-cutoff-2_005_000_000)


if __name__=="__main__":
    tt,cutoff=map(int,sys.argv[1:3])
    args=sys.argv[3:]
    split=int(args.pop(0)) if args and args[0]!='--check' else None
    profile=parameters(tt,cutoff,split)
    if args:
        assert args.pop(0)=='--check'
        threshold=int(args.pop(0))
        known=set(primes(threshold))|set(map(int,args))
        print(integer_replay(profile,known,cutoff))
    else:
        print(json.dumps(profile,separators=(',',':')))
