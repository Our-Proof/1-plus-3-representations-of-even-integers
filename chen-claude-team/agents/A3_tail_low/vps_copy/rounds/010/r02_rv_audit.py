"""Independent directed short-window density certificate with published theta caps."""
from fractions import Fraction as Q

# Independent series for directed logs: log(t)=2 atanh((t-1)/(t+1)).
def ld(v):
    v=Q(v); k=0
    while v>=2: v/=2; k+=1
    while v<1: v*=2; k-=1
    def ser(t):
        u=(t-1)/(t+1); n=30
        lo=2*sum(u**(2*j+1)/(2*j+1) for j in range(n))
        return lo,lo+2*u**(2*n+1)/((2*n+1)*(1-u*u))
    lo,hi=ser(v); a,b=ser(Q(2))
    return lo+k*(a if k>=0 else b),hi+k*(b if k>=0 else a)

# All odd integers with at most two prime factors, excluding one.
def fac(n):
    facs=[]; p=2
    while p*p<=n:
        while n%p==0: facs.append(p); n//=p
        p+=1
    if n>1:facs.append(n)
    return facs
S=[n for n in range(3,201,2) if len(fac(n))<=2]
s=len(S);T=sum((__import__('functools').reduce(lambda v,p:v*Q(p-1,p-2),set(fac(b-a))-{2},Q(1)) for ia,a in enumerate(S) for b in S[ia+1:]),Q(0))
assert s==82 and T==Q(878453893202673938,176478883818237)
C=Q(1320324,10**6)
# Table 14 of Broadbent et al. (v2, page 31), symmetric hatted caps.
THE=[(42,Q('2.1482e-8')),(45,Q('1.1084e-8')),(50,Q('1.1344e-9')),(60,Q('1.2312e-11'))]
RV=[(24,0),(25,1),(26,2),(27,3),(28,4),(29,5),(31,6),(34,7),(36,Q(15,2)),(42,8),(44,Q(81,10)),(48,Q(82,10)),(60,Q(83,10))]
Xmin=2*10**18
T19=ld(10**19)[0]
assert ld(Xmin)[0]>42

def cert(r0,r1):
    # For 1/r1<=H/x<=1/r0, L=log x in [42,67].
    c=ld(r1)[1]; b=ld(1+Q(1,r0))[1]
    # Subdivide L finely. All chosen bounds are proved throughout each box.
    best=Q(10); where=None
    for i in range(420,670):
        l=Q(i,10); u=l+Q(1,10)
        cap=[val for lb,val in THE if l>=lb][-1]
        e=Q(200*r1,Xmin)+cap*(2*r1+1)
        if u+b < T19:
            # Büthe: theta(x)<=x and theta(y)>=y-1.95 sqrt(y).
            # Since y<=2x, x>=2e18, sqrt(y)/x<=10^-9.
            e=min(e,Q(200*r1,Xmin)+Q(195,10**11)*r1)
        av=[val for lb,val in RV if l-c>=lb]
        if not av or e>=1:return 0,(i,r0,r1,'outside sieve')
        A=av[-1]
        # Direct monotone, independently bounded expression in each closed box.
        den=s*(u+b)/(1-e)+16*C*T*(u+b)**2/((l-c)*(l-c+A)*(1-e)**2)
        lower=2*s*s/den/(1+Q(2*r1,Xmin))
        if lower<best:best=lower;where=(l,u,A)
    return best,where

def dec(q):return str(q.numerator*10**12//q.denominator/10**12)
if __name__=='__main__':
    print('s,T',s,T)
    m=Q(1); a=1
    for b in (10,100,1000,10000,100000,1000000,2000000,5000000,10000000):
        l,w=cert(a,b)
        if not l:print('not certified',a,b,w);break
        m=min(m,l)
        print('ratio 1/'+str(b),dec(l),'worst log x box',w,'cumulative',dec(m))
        a=b
