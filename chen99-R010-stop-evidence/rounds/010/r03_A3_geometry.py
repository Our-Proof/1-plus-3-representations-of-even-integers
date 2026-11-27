"""Which true triple geometry can have a positive DIRECT Table 1.9 class-prefix lower?"""
from fractions import Fraction as F
from math import isqrt,prod
from bisect import bisect_right
from r03_A3_smallmod import conductors
from r03_directional import H,logb,ceilq
X=H-5001
S=10**15
TARGET=35070380895445


def primes_to(n):
    flags=bytearray(b'\x01')*(n+1);flags[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if flags[p]:flags[p*p::p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(5001,n+1) if flags[p]]


def main():
    hs=conductors(100000)
    rows=[]
    for h,ps in hs:
        phi=prod(p-1 for p in ps)
        # Direct theta class prefix positive requires sqrt(c_up)-sqrt(c_lo)>2.072 phi.
        # c_lo>=5001, use lower root 70 to enlarge the feasible pair-product domain.
        critical=(F('2.072')*phi+70)**2
        upper_pair= X//critical
        rows.append((h,phi,critical,upper_pair))
    largest=max(r[3] for r in rows)
    pmax=largest//5001
    P=primes_to(pmax);w=[(S+p-1)//p for p in P];pref=[0]
    for v in w:pref.append(pref[-1]+v)
    print('moduli, maximal pair product, sieve limit, actual primes',len(rows),largest,pmax,len(P),flush=True)
    # Exact directed reciprocal sums; log denominators are rounded to keep
    # an outward rational total without growing denominators unnecessarily.
    Q=10**12
    ideal=bt=0
    for h,phi,c,K in rows:
        rc=0
        for i,a in enumerate(P):
            if a*a>K:break
            j=bisect_right(P,K//a)
            if j>i+1:rc+=w[i]*(pref[j]-pref[i+1])
        mass=F(rc,S*S)
        # Ordinary prime number upper pi(v)<v/(log v-1.1), v>=60184.
        assert c>60184 and c>h+1
        raw=F(X)*mass/(logb(c)[0]-F('1.1'))
        # Ideal reference uses wheel density and ideal class distribution
        # only; it is NOT an actual upper bound on the true F_h.
        ideal+=ceilq(raw*F(33,128*phi)*Q)
        # Actual unconditional upper for this eligible support, ignoring W.
        ub=2*F(X)*mass/(phi*logb((c-1)/h)[0])
        bt+=ceilq(ub*Q)
    print('ideal geometric reference upper',ceilq(F(ideal,Q)))
    print('actual BT upper ignoring W',ceilq(F(bt,Q)),'target',TARGET)

if __name__=='__main__':main()
