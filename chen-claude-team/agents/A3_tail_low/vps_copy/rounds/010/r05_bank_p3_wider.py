"""Conservative grouped, fully directed P3 charge test on N∈[4e18,4.01e18].
No large prime bank enumeration: exact r<=10^6; grouped pi endpoints above.
"""
from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache
from pathlib import Path
import sys
from r03_directional import H,U,logb,sqrt_hi,ceilq,down,up
from r03_finiteheight_ap import PP
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'009'))
from r02_energy_sum import pi
h=H//8;hm=U//8;XLO=H-h-2
S=(3,5,7,11,13,17,19,23,29);LEVEL=100000;PIS=10**18
# Root certificate from r05_bank_longwindow, deliberately rounded down.
ROOT=F(205986865,10**9)
# Use fixed BMOR smoothing on every needed q<=1e5, grouping q and phi.
m=19;c=F(11,2);PI=F('3.14159');C1=F('.399');C2=F('5.338');l100=logb(10**8)[1];LU=logb(U)[1];UR=sqrt_hi(U)
assert m*c*LEVEL/F(10**8)<F(XLO-4,XLO-2)
B1=logb(LEVEL)[1]/PI+C1*logb(LEVEL)[1]+C2
# The following uniform low-zero sum safely replaces log q, log T individually,
# uses log(q)*log(T)+log(T)^2/2 <= log(1e8)^2/2.
lozero=2*B1+l100/PI+(C1*l100+C2)/1000+l100*l100/(2*PI)+C1*(logb(LEVEL)[1]+1)+C2
# w term: ≤ 1/2+Σ_{p|q}1/(p−1) ≤ 1/2+log2 LEVEL as crude bound.
w=F(18)*LU+4*logb(LEVEL)[1]+F('13.4')
@lru_cache(None)
def e_add(q):
    # Non-smoothing part parameter q is bounded by the supplied upper endpoint.
    delta=c*q/F(10**8);Tlo=F(10**8,q)
    high=(F(m+1)/PI*(l100/m+F(1,m*m))+(C1*(l100+F(1,m+1))+C2)/Tlo)
    high*=U*(2/c)**m*(1+m*delta)**(m+1)
    return ceilq(high+UR*(1+m*delta/2)*lozero+w)

# Fixed-point log floor. HW64 is exact, not a floating approximation.
HW64=h**64
@lru_cache(None)
def logratio(q):
    if q>=h:return F(0)
    b=(HW64//q**64).bit_length()-1
    return F(693147*b,64*10**6)

# φ(d) exact for d a root-wheel divisor, and d products of remaining exclusions.
@lru_cache(None)
def pdata(ps):
    return prod(ps),prod(r-1 for r in ps),prod(r-2 for r in ps)

@lru_cache(None)
def mv_parts(ps):
    return prod(F(r-2,r-1) for r in ps),sum(logb(r)[1]/(r-1) for r in ps)

@lru_cache(None)
def cap_group(lo,hi,a,wheel=S):
    """Upper θ/h times φ(r^a), uniform for primes lo<=r<=hi, r>29."""
    rmax=hi**a;pm=(hi-1)*hi**(a-1)
    # q = r^a*d, φ(q)=φ(r^a)*φ(d). Conditioning on any wheel prefix
    # leaves product(s-2) reduced classes, each eligible for BT.
    @lru_cache(None)
    def crude(d,fd,ps):
        best=F(10**30)
        for k in sorted(set([0,len(ps),min(2,len(ps)),min(5,len(ps)),min(7,len(ps))])):
            D,PD,cnt=pdata(ps[:k]);qq=rmax*d*D;phiD=fd*PD
            # parity: every p in this large prime window is odd; a unit class
            # mod odd qq has at most floor(length/(2qq))+1 integer points.
            # φ(r^a)/r^a <=1, so the bound is uniform without replacing r by hi.
            cap=F(cnt)*LU*(F(1,2*d*D)+F(pm,h))
            if (ln:=logratio(qq))>0:cap=min(cap,2*LU*cnt/(phiD*ln))
            # Direct analytic MV Cor1 retaining all still-unused wheel primes.
            den,loss=mv_parts(ps[k:]);B=logratio(6*qq)/2-loss
            if B>0:cap=min(cap,F(cnt,phiD)*LU*den*(1+F(qq,h))/B)
            if cap<best:best=cap
        return best
    @lru_cache(None)
    def solve(d,fd,k):
        ps=wheel[:k];top=crude(d,fd,ps)
        if rmax*d>LEVEL:return F(0),top
        qmax=rmax*d
        error=F(e_add(qmax))+U*m*c*F(lo,lo-1)*F(d,fd)/(2*10**8)
        # θ class: 2E + PP downward, 2E upward, all divide by h then multiply φ(r^a).
        l=max(F(0),F(1,fd)-pm*(2*error+PP)/h);u=min(top,F(1,fd)+pm*2*error/h)
        if not k:return l,u
        p=wheel[k-1];al,au=solve(d,fd,k-1);bl,bu=solve(d*p,fd*(p-1),k-1)
        return max(F(0),al-bu),min(top,au-bl)
    val=solve(1,1,len(wheel))[1]
    assert val>=0
    # Round to 10^-9 upwards; all later grouped sums use integer fixed point.
    return F(ceilq(val*10**9),10**9)

# Small r list; one sieve up to 1e6 (not the p bank or target range).
TOP=1_000_000
flags=bytearray(b'\1')*(TOP+1);flags[:2]=b'\0\0'
for p in range(2,isqrt(TOP)+1):
    if flags[p]:flags[p*p::p]=b'\0'*((TOP-p*p)//p+1)
PS=[p for p in range(31,TOP+1) if flags[p]]
from bisect import bisect_left,bisect_right

# Half-open boundaries for exact low r; above 1e6 use repeated ~1.1 ratio.
bounds=[31]
while bounds[-1]<=TOP:
    x=bounds[-1];bounds.append(min(TOP+1,max(x+1,(21*x+19)//20)))
while bounds[-1]<=2**30:
    x=bounds[-1];bounds.append(max(x+1,(11*x+9)//10))
# Insert dyadic Y boundaries and 100001 so each band is wholly inside/outside menu.
B=sorted(set(bounds+[100001,1000001]+[1<<b for b in range(15,31)]))

@lru_cache(None)
def root_for(wheel):
    val=ROOT;old=S
    for p in wheel[len(S):]:
        val-=cap_group(p,p,1,old)/(p-1)
        old=old+(p,)
    return val

def groups(bits,wheel):
    Y=1<<bits;threshold=64*4*bits-(hm**64).bit_length()
    assert threshold>0
    root=root_for(wheel)*threshold
    total=F(0);lofee=F(0);hifee=F(0);repfee=F(0);cnt=0
    for l,u in zip(B,B[1:]):
        if l>=Y:break
        l=max(l,wheel[-1]+1);hi=u-1;assert hi<Y
        if l>hi:continue
        # Single primes: exact per-r reciprocal and directed charges until 1e6.
        def rate(p):return min(threshold,64*bits-(p**64).bit_length()+1)
        if hi<=TOP:
            pp=PS[bisect_left(PS,l):bisect_right(PS,hi)]
            if not pp:continue
            w=F(sum(ceilq(F(rate(p)*PIS,p-1)) for p in pp),PIS);cnt+=len(pp)
        else:
            # pi(hi)-pi(l-1), both directed. Charge monotone in r.
            n=pi(hi)[1]-pi(l-1)[0];assert n>=0
            n=min(n,hi-l+1);w=F(n*rate(l),l-1);cnt+=n
        fee=w*cap_group(l,hi,1,wheel);total+=fee
        if hi<=100000:lofee+=fee
        else:hifee+=fee
        # Repeat powers below 1e5: exact r list, grouped normalized cap.
        if hi<=100000:
            a=2
            while l**a<=hm:
                ww=F(sum(ceilq(F(rate(p)*PIS,(p-1)*p**(a-1))) for p in pp if p**a<=hm),PIS)
                if ww:
                    v=ww*cap_group(l,hi,a,wheel);repfee+=v;total+=v
                a+=1
    # All repeated powers r>100000: integer-class upper (ignore root/parity).
    # Σ_{r>100000} Σ_{a≥2}1/r^a <=1/100000, and at most Y*bit_length(hm) terms.
    v=threshold*LU*(F(1,100000)+F(Y*hm.bit_length(),h));repfee+=v;total+=v
    print('wheel',wheel[-1],'root frac',float(root_for(wheel)),'bits',bits,'threshold',threshold,'theta root charge',float(root),'fees first low high rep',float(lofee),float(hifee),float(repfee),'total',float(total),'root-total',float(root-total),'relative',float(total/root),'prime count upper',cnt,flush=True)
    return root-total

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--cut',type=int,default=73);p.add_argument('--bits',type=int,default=24);args=p.parse_args()
    wheel=S+tuple(p for p in PS if p<=args.cut)
    print('root',wheel,float(root_for(wheel)),flush=True)
    groups(args.bits,wheel)
