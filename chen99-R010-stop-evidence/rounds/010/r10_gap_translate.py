"""Independent trial-division search for translated 927-odd-point P2 windows."""
from math import gcd,isqrt
from argparse import ArgumentParser
G=1854; A=142*10**18; STAR=A-137; LO=10**20

def omega(n):
    c=0
    for q in range(2,isqrt(n)+1):
        while n%q==0:n//=q;c+=1
        if q*q>n:break
    return c+(n>1)

def first_window(D,limit):
    """The first bad-free run of G/2 odd integers, starting at d>=3."""
    assert D>0 and D%2==0
    prev=1
    for d in range(3,limit+1,2):
        if gcd(d,D)==1 and omega(d)>2:
            if d-prev>G:return prev+2,prev+G,prev,d
            prev=d
        elif d-prev==G:
            # Candidate has all G/2 odd positions verified. To supply the
            # earliest following bad point, continue small trial division.
            nxt=next((j for j in range(d+2,limit+1,2) if gcd(j,D)==1 and omega(j)>2),None)
            return prev+2,d,prev,nxt
    return None

def audit(D,limit=100000):
    ans=first_window(D,limit)
    if ans is None:return {'D':D,'searched':limit,'window':None}
    a,b,prev,nxt=ans
    assert b-a==G-2 and all(gcd(d,D)>1 or omega(d)<=2 for d in range(a,b+1,2))
    # For the fixed 1e20..A interval, every candidate prime exceeds max
    # prime divisor D if it exceeds D itself; all supplied D are small.
    N0=(LO//D+1)*D;N1=A//D*D;cnt=A//D-LO//D
    assert cnt>0 and N0-b>D and N1-a<=STAR
    return {'D':D,'window':[a,b], 'previous_bad':prev if prev>1 else None,'next_bad':nxt,
            'first':N0,'last':N1,'count':cnt,'prime_min':N0-b,'prime_max':N1-a,
            'window_safe_max':STAR+a,'last_extended':(STAR+a)//D*D}

if __name__=='__main__':
    p=ArgumentParser(description=__doc__);p.add_argument('D',nargs='*',type=int,default=[210*13*17*19*23]);p.add_argument('--limit',type=int,default=100000);a=p.parse_args()
    for D in a.D:print(audit(D,a.limit))
