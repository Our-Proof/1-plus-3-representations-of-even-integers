"""Independent direct event/residual audit of the 02 arbitrary real short-weight obstruction.
Does not construct Q or use its stored entries. Input only the proposed singleton vector.
"""
from fractions import Fraction as F
from math import isqrt
from bisect import bisect_right
from pathlib import Path
S=10**25;K=10**7;R=20000;M=10079503918050280;L=4755384658808120
P=[p for p in range(17,5001) if all(p%d for d in range(2,isqrt(p)+1))]
n=len(P);den=[p-1 for p in P];xs=[F(1,d) for d in den];c=F(3,20)
H=sum(xs);E2=(H*H-sum(x*x for x in xs))/2;E3=(H**3-3*H*sum(x*x for x in xs)+2*sum(x**3 for x in xs))/6

def cdiv(a,b):return -(-a//b)
def box(q):return q.numerator*S//q.denominator,cdiv(q.numerator*S,q.denominator)
def mulbox(l,u,v):return (l*v,u*v) if v>=0 else (u*v,l*v)
def run(path):
    lines=Path(path).read_text().splitlines();print('trial rows',len(lines),flush=True)
    # Parse two columns p, integer numerator, permitting a header.
    data={}
    for line in lines:
        try: p,v,k=map(int,line.split())
        except ValueError: continue
        assert k==K and p not in data
        data[p]=v
    V=[data[p] for p in P];assert all(-K*2<v<0 for v in V)
    hl,hu=box(H);xl,xu=zip(*(box(x) for x in xs));wl=[];wu=[]
    # Work with a common denominator 6 S K^2 for objective, residual scaled 2 S K.
    p0=1-H+E2-c*E3;obj=box(p0)[0]*6*K*K
    rl=[0]*n;ru=rl.copy()
    for i,x in enumerate(xs):
        a,b=box(x*(1-H+x+c*(E2-x*(H-x))));assert a>0
        wl.append(a);wu.append(b);w=K+V[i]
        obj+=6*a*w*w;u,v=mulbox(a,b,2*w);rl[i]+=u;ru[i]+=v
    SL=[0]*(n+1);SU=SL.copy();YL=SL.copy();YU=SL.copy();ZL=SL.copy()
    for i in range(n-1,-1,-1):
        SL[i]=SL[i+1]+xl[i];SU[i]=SU[i+1]+xu[i]
        YL[i]=YL[i+1]+xu[i]*V[i];YU[i]=YU[i+1]+xl[i]*V[i]
        ZL[i]=ZL[i+1]+xl[i]*V[i]**2
    def zbox(i,j):
        # z = x_i*x_j[1-c(H-x_i-x_j)] rounded on S
        bot=20*den[i]*den[j]
        return (20*S-3*(hu-xl[i]-xl[j]))//bot,cdiv(20*S-3*(hl-xu[i]-xu[j]),bot)
    cut=[bisect_right(P,R//p) for p in P]
    # Exact no-supported-pair event groups; summing each no-support triple via its three edges.
    npe=0
    for i in range(n):
        k=cut[i];a=V[i]
        for j in range(max(i+1,k),n):
            b=V[j];zlo,zhi=zbox(i,j);assert zlo>=0
            bot=20*den[i]*den[j]
            mlo=SL[k]-xu[j]-(xu[i] if i>=k else 0)
            mhi=SU[k]-xl[j]-(xl[i] if i>=k else 0)
            tlo=max(0,3*mlo//bot);thi=cdiv(3*mhi,bot)
            # Pair square and the cubic square's distributed constant/linear/diagonal/cross parts.
            s=K+a+b;obj+=6*zlo*s*s
            aa=2*K*K+6*K*(a+b)+3*(a*a+b*b)+12*a*b
            obj+=mulbox(tlo,thi,aa)[0]
            u,v=mulbox(zlo,zhi,2*s)
            rl[i]+=u;ru[i]+=v;rl[j]+=u;ru[j]+=v
            u,v=mulbox(tlo,thi,K+a+2*b);rl[i]+=u;ru[i]+=v
            u,v=mulbox(tlo,thi,K+b+2*a);rl[j]+=u;ru[j]+=v
            npe+=1
    print('unsupported pairs',npe,flush=True)
    # Unique supported pair groups eliminated by minimization over its arbitrary pair weight.
    AL=[0]*(n+1);AU=AL.copy();BL=AL.copy();BU=AL.copy();edges=0
    for i in range(n):
        k=cut[i]
        for j in range(i+1,k):
            t=c*xs[i]*xs[j];zlo,zhi=zbox(i,j);edges+=1
            Dlo=F(zlo,S)+t*F(SL[k],S);Dhi=F(zhi,S)+t*F(SU[k],S)
            assert Dlo>0
            ylo=F(YL[k],S*K);yhi=F(YU[k],S*K);assert yhi<=0
            lower=t*F(ZL[k],S*K*K)-t*t*ylo*ylo/Dlo
            obj+=(lower.numerator*6*S*K*K)//lower.denominator
            al,au=box(t);bl=box(t*t*ylo/Dlo)[0];bu=box(t*t*yhi/Dhi)[1]
            AL[k]+=al;AU[k]+=au;BL[k]+=bl;BU[k]+=bu
    for i in range(n):
        if i:AL[i]+=AL[i-1];AU[i]+=AU[i-1];BL[i]+=BL[i-1];BU[i]+=BU[i-1]
        # Residual x_i(A v_i-B), with A>=0,B<=0 and v_i<0.
        rl[i]+=2*(AU[i]*V[i]-BU[i]*K)//den[i]
        ru[i]+=cdiv(2*(AL[i]*V[i]-BL[i]*K),den[i])
    assert all(a<=b for a,b in zip(rl,ru));print('supported pairs',edges,flush=True)
    # Single-hit masses guarantee Q>=diag(w); residual correction in exact rational arithmetic.
    loss=sum(cdiv(max(abs(a),abs(b))**2,4*K*K*w) for a,b,w in zip(rl,ru,wl))
    value=F(obj,6*S*K*K)-F(loss,S)
    assert value*M>L
    print('objective lower',float(F(obj,6*S*K*K)),'residual upper',float(F(loss,S)))
    print('minimum lower bill',value.numerator*M//value.denominator,'excess floor',(value*M-L).numerator//(value*M-L).denominator)
if __name__=='__main__':
    import sys
    run(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('r02_robust_trial.tsv'))
