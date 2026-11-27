"""True triple-hit lower bound via exact low-factor wheel histograms and BMOR.

For each h residue u, lower bound the number of low factor pairs for ANY
wheel phase by first fixing the allowed mod 3 coordinate, then subtracting
four maximum one-wheel-coordinate occupancies.  Large factor c only needs
an AP bound modulo h, not modulo W*h or 3*r*h.
"""
from array import array
from fractions import Fraction as F
from itertools import combinations
from bisect import bisect_right
from math import gcd,prod,isqrt,log,factorial
from functools import lru_cache
from r03_directional import P,H,logb,sqrt_hi,ceilq,floorq
from r07_unweighted_triple_cut import mass

W=15015
M=10079503918050280
TARGET=122431883131121
LATEST_TARGET=35070380895445
A_TOP=15000
B_TOP=30000
R=(5,7,11,13)
X=(H-5001)//(A_TOP*B_TOP)
K=B_TOP
A=[p for p in P if 5000<p<=A_TOP]
B=[p for p in P if A_TOP<p<=B_TOP]


def conductors(cut=200000):
    ps=[p for p in P if 17<=p<=5000]
    out=[]
    for i,p in enumerate(ps[:-2]):
        if p*ps[i+1]*ps[i+2]>cut:break
        for j in range(i+1,len(ps)-1):
            q=ps[j]
            if p*q*ps[j+1]>cut:break
            for r in ps[j+1:]:
                h=p*q*r
                if h>cut:break
                out.append((h,(p,q,r)))
    return sorted(out)


def low_pairs(limit=A_TOP*B_TOP):
    vals=array('I');ws=array('H')
    for a in A:
        bb=B[:bisect_right(B,limit//a)]
        vals.extend(a*b for b in bb)
        ws.extend(a*b%W for b in bb)
    assert len(vals)==len(ws)==sum(bisect_right(B,limit//a) for a in A)
    return vals,ws


def g_counts(h,vals,ws):
    # Precompute the true wheel coordinates for all units.
    labels=[None]*W
    for w in range(W):
        if gcd(w,W)==1:labels[w]=(w%3-1,*(w%r-1 for r in R))
    n3=array('I',[0])*(2*h)
    n3r=[array('I',[0])*(2*h*(r-1)) for r in R]
    # 3,5,r joint table, only for r=7,11,13.
    n35r=[array('I',[0])*(2*h*4*(r-1)) for r in R[1:]]
    c5,c7,c11,c13=n3r
    j7,j11,j13=n35r
    for m,w in zip(vals,ws):
        u=m%h
        al,b5,b7,b11,b13=labels[w]
        d=2*u+al
        n3[d]+=1
        c5[4*d+b5]+=1;c7[6*d+b7]+=1;c11[10*d+b11]+=1;c13[12*d+b13]+=1
        e=4*d+b5
        j7[6*e+b7]+=1;j11[10*e+b11]+=1;j13[12*e+b13]+=1
    assert sum(n3)==len(vals)
    assert all(sum(v)==len(vals) for v in n3r+n35r)
    g1sum=g2sum=gmax=positive=0;least1=least2=len(vals);gs=[]
    for u in range(1,h):
        if gcd(u,h)!=1:continue
        a1=[];a2=[]
        for al in (0,1):
            d=2*u+al;tot=n3[d]
            assert all(sum(v[(r-1)*d:(r-1)*(d+1)])==tot for v,r in zip(n3r,R))
            a1.append(tot-sum(max(v[(r-1)*d:(r-1)*(d+1)]) for v,r in zip(n3r,R)))
            for b5 in range(4):
                allowed=tot-c5[4*d+b5];debt=0
                for marg,joint,r in zip(n3r[1:],n35r,R[1:]):
                    d0=(r-1)*d;e0=(r-1)*(4*d+b5)
                    # Complement of the forbidden mod-5 class, then one
                    # forbidden residue mod r. This is an actual count.
                    debt+=max(marg[d0+j]-joint[e0+j] for j in range(r-1))
                a2.append(allowed-debt)
        v1=max(0,min(a1));v2=max(0,min(a2));v=max(v1,v2)
        g1sum+=v1;g2sum+=v2;gmax+=v;positive+=bool(v);gs.append(v)
        least1=min(least1,v1);least2=min(least2,v2)
    return g1sum,g2sum,gmax,positive,least1,least2,gs


@lru_cache(maxsize=64)
def li_interval_lower(l,u,n=6):
    # Repeated integration by parts; final remainder is nonnegative.
    a=logb(l)[0];b=logb(u)[1]
    return sum(factorial(j-1)*(F(u)/b**j-F(l)/a**j) for j in range(1,n+1))


@lru_cache(maxsize=64)
def li_prefix_upper(u,n=6):
    ell=logb(u)[0]
    return (F(sqrt_hi(u))/logb(2)[0]+sum(factorial(j-1)*F(u)/ell**j for j in range(1,n+1))
            +factorial(n)*u*(2/ell)**(n+1))


def pi_ap_bounds(h,ps,l=K,u=X):
    phi=prod(p-1 for p in ps)
    assert h==prod(ps) and h<=10**5 and u<=10**11 and 2<=l<u
    # Theorem 1.9 separate endpoints with 2.072 sqrt(x), and its pi bound.
    theta=F(u-l,phi)-F('2.072')*(sqrt_hi(u)+sqrt_hi(l))
    a=theta/logb(u)[1]
    b=li_interval_lower(l,u)/phi-F('2.734')*(F(sqrt_hi(u))/logb(u)[0]+F(sqrt_hi(l))/logb(l)[0])
    lower=max(0,ceilq(a),ceilq(b))
    upper=floorq(min(li_prefix_upper(u)/phi+F('2.734')*sqrt_hi(u)/logb(u)[0],F(2*(u-l),phi)/logb(F(u-l,h))[0]))
    # Büthe Theorem 2 (1.9,1.10), using li difference = Li difference.
    e=F(sqrt_hi(u))/logb(u)[0]*(F('1.95')+F('3.9')/logb(u)[0]+F('19.5')/logb(u)[0]**2)
    total=max(phi*lower,ceilq(li_interval_lower(l,u)-e))
    assert lower<=upper and total<=phi*upper
    return lower,upper,total,theta


def weighted_lower(gs,lo,hi,total):
    # The map c=N/u permutes unit classes.  To minimize a weighted count
    # with identical lower and upper class limits, fill extra mass into
    # the lowest-weight classes first.  Only integer arithmetic is used.
    base=lo*sum(gs);remaining=max(0,total-lo*len(gs));cap=hi-lo
    for weight in sorted(gs):
        add=min(cap,remaining);base+=add*weight;remaining-=add
        if remaining==0:break
    assert remaining==0
    return base


def extend_prefix(h,ps,multiple=2):
    from pathlib import Path
    basefile=Path(__file__).with_name(f'r03_A3_g{h}.txt')
    gs=[int(x) for x in basefile.read_text().split()]
    assert len(gs)==prod(p-1 for p in ps)
    u=X*multiple
    lim=(H-5001)//u
    vals,ws=low_pairs(lim)
    g1,g2,gm,pos,m1,m2,gs2=g_counts(h,vals,ws)
    print('extra prefix',h,'u',u,'pair product upper',lim,'true pairs',len(vals),'sum g2',gm,'positive units',pos,flush=True)
    assert len(gs)==len(gs2)
    # smaller pair set is usable also in the earlier prefix, so take a
    # monotone lower envelope. Positive partial summation on cumulative
    # AP counts uses only long prefixes, not short interval differences.
    w1=[max(a,b)-b for a,b in zip(gs,gs2)]
    lo1,hi1,t1,_=pi_ap_bounds(h,ps,K,X)
    lo2,hi2,t2,_=pi_ap_bounds(h,ps,K,u)
    v0=weighted_lower(gs,lo1,hi1,t1)
    v1=weighted_lower(w1,lo1,hi1,t1)
    v2=weighted_lower(gs2,lo2,hi2,t2)
    lower=v1+v2
    print('base, first-prefix term, extended-prefix term, new total',v0,v1,v2,lower,flush=True)
    path=Path(__file__).with_name(f'r03_A3_g{h}_{multiple}x.txt');path.write_text('\n'.join(map(str,gs2))+'\n')
    return max(v0,lower)


def main():
    import sys
    if len(sys.argv)>1 and sys.argv[1]=='--prefix':
        h,ps=conductors()[int(sys.argv[2]) if len(sys.argv)>2 else 0]
        print('final prefix lower',extend_prefix(h,ps,int(sys.argv[3]) if len(sys.argv)>3 else 2),flush=True)
        return
    how_many=int(sys.argv[1]) if len(sys.argv)>1 else 1
    start=int(sys.argv[2]) if len(sys.argv)>2 else 0
    hs=conductors()
    print('A,B population and c interval',len(A),len(B),K,X,'pairs',len(A)*len(B),flush=True)
    print('modulus counts for h<=200000: multiplier, q<=1e5, q<=4e5')
    for a in (1,3,15,21,33,39,30030):
        print(a,mass(min(200000,100000//a))[0],mass(min(200000,400000//a))[0])
    vals,ws=low_pairs();total=0
    for h,ps in hs[start:start+how_many]:
        g1,g2,gmax,positive,m1,m2,gs=g_counts(h,vals,ws)
        c,hi,total_c,theta=pi_ap_bounds(h,ps)
        lower=weighted_lower(gs,c,hi,total_c)
        assert lower>=c*gmax
        from pathlib import Path
        path=Path(__file__).with_name(f'r03_A3_g{h}.txt')
        path.write_text('\n'.join(str(g) for g in gs)+'\n')
        total+=lower
        print('h',h,ps,'g1/g2/gmax',g1,g2,gmax,'positive units',positive,
              'minimum g1/g2',m1,m2,'theta per class lower',floorq(theta),'c per class',c,
              'c cap',hi,'c total lower',total_c,'F_h baseline',c*gmax,'F_h LP lower',lower,'cumulative A3',total,flush=True)
    print('target snapshot',TARGET,LATEST_TARGET,'partial A3 fractions',total/TARGET,total/LATEST_TARGET,flush=True)

if __name__=='__main__':main()
