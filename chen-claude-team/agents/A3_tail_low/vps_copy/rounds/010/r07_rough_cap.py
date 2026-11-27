"""Local progression cap using all three or more prime factors of a bad integer."""
from bisect import bisect_left
from math import isqrt
from r07_transition import B,W,CLASSES,UNIT,ceildiv,weights,sieve_data

def iroot(n,k):
    lo=0;hi=1<<ceildiv(n.bit_length(),k)
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**k<=n:lo=mid
        else:hi=mid
    return hi if hi**k<=n else lo

Y=8_000_000
J=32
Q=10**15
H0=23_529_412
DIMS=(1,29,59,127,251,509,1021,2039)
def parameters(rows,h0=H0):
    # beta_p counts the number of j for which p^J Y^(3j) < Y^J B^j.
    cuts=sorted(iroot((Y**J*B**j-1)//Y**(3*j),J) for j in range(J))
    prime=bytearray(b'\1')*(Y+1)
    prime[:2]=b'\0\0'
    for p in range(2,isqrt(Y)+1):
        if prime[p]:
            prime[p*p::p]=b'\0'*((Y-p*p)//p+1)
    tables={d:sieve_data(rows,d) for d in DIMS}
    chunks={}
    repeated=0
    for p in range(5001,Y):
        if not prime[p]:continue
        beta=J-bisect_left(cuts,p)
        if not beta:continue
        # Each p^k, k>=2, contributes at most B/(h*p^k)+1. Sum the reciprocal
        # powers over all integers >5000 by telescoping; count the +1 terms separately.
        pk=p*p
        while pk<=B:
            repeated+=beta
            pk*=p
        group=p.bit_length()
        s=chunks.setdefault(group,[0,0])
        s[0]+=beta*ceildiv(Q,p)
        s[1]+=beta
    fixed={}
    for mass,count in chunks.values():
        def cost(d):
            g,c=tables[d][1]
            return ceildiv(CLASSES*B*UNIT*mass,W*h0*g*Q)+ceildiv(15*c*c*count,g*g)
        best=min(DIMS,key=cost)
        z=fixed.setdefault(best,[0,0])
        z[0]+=mass
        z[1]+=count
    # The sharper prime sum upper uses actual p with weight beta, and a geometric tail:
    # sum_{k>=2} p^-k = 1/(p(p-1)).
    recips=sum((J-bisect_left(cuts,p))*ceildiv(Q,p*(p-1)) for p in range(5001,Y) if prime[p])
    return [(tables[d],m,c) for d,(m,c) in fixed.items()],recips,repeated

def local(h,ds,config):
    tables,recips,repeats=config
    numerator=ceildiv(B*recips,h*Q)+repeats
    for table,mass,count in tables:
        g=sum(mu*table[d][0] for d,mu,_ in ds if d in table)
        c=sum(mu*table[d][1] for d,mu,_ in ds if d in table)
        numerator+=ceildiv(CLASSES*B*UNIT*mass*g+15*W*h*Q*c*c*count,W*h*Q*g*g)
    return ceildiv(numerator,J)
if __name__=='__main__':
    from r07_transition import divisors,prime_factors
    config=parameters(weights())
    for h in (17*19*31*2351,23*29*31*1091,401*59999):
        print(h,local(h,divisors(prime_factors(h)),config))
