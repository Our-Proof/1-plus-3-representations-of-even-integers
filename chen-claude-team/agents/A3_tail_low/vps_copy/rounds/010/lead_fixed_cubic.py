"""Fixed 2- and 3-power progressions with signed cube-root order certificates."""
from math import gcd, isqrt
from lead_cubic_goldbach import certificate_valid, least_power, prime_base, witness
from lead_smooth23 import trace, probable_filter


def parameters(n):
    if n < 4 or n % 2:
        raise ValueError('an even target >=4 is required')
    b = least_power(2,n)
    c = 3
    while (c-1)**3 <= n:
        c *= 3
    sign = -1 if n % 3 == 1 else 1
    first = sign + c*((n-1-sign)*pow(c,-1,b) % b)
    return b,c,sign,first % (b*c)


def minus_factors(m,c):
    """Possible proper factorization after a successful signed order test."""
    quotient = (m+1)//c
    residue = quotient % c
    for difference in (residue,residue-c):
        if abs(difference) >= c:
            continue
        product = (quotient-difference)//c
        if product < 1:
            continue
        disc = difference*difference + 4*product
        root = isqrt(disc)
        if root*root != disc or (root+difference)%2:
            continue
        u,v = (root+difference)//2,(root-difference)//2
        if min(u,v) >= 1:
            assert (c*u-1)*(c*v+1) == m
            return c*u-1,c*v+1
    return None


def minus_order(m,c,t,degree=3):
    if m<3 or m%2==0 or c<3 or (m+1)%c or gcd(t*t-4,m)!=1 or (c-1)**degree<=m:
        return False
    f=c
    while f>1 and f%3==0:
        f//=3
    return c>=3 and f==1 and trace(t,(m+1)//3,m)==m-1


def check_range():
    # For x >= 3,000,000, BC <= 6*x*(x+1), (N-5)/BC >= (x-2)/6.
    # Below it B,C change only at the two interior breakpoints listed here.
    lower = 4*10**18
    cap = 3_000_000**3
    starts = {lower}
    for base,offset in ((2,0),(3,1)):
        f=base
        while (f-offset)**3<cap:
            cut=(f-offset)**3
            even=cut+cut%2
            if lower<even<cap:
                starts.add(even)
            f*=base
    result=[]
    for n in sorted(starts):
        b,c,_,_=parameters(n)
        result.append((n,b,c,(n-5)//(b*c)))
    assert min(row[-1] for row in result)==404017
    return result


def selftest():
    for m in range(5,1000,2):
        c=3
        while (m+1)%c==0:
            if (c-1)**3>m:
                accepted=any(minus_order(m,c,t) for t in range(m))
                certified=accepted and minus_factors(m,c) is None
                assert certified==prime_base(m),(m,c)
            c*=3
    print('signed certificate exhaustive comparison through 999 passed')


def sample(n):
    probable=probable_filter()
    b,c,sign,start=parameters(n)
    for q in range(start,n-2,b*c):
        if q<=2 or not probable(q) or not probable(n-q):
            continue
        p=n-q
        w=witness(p,b,2)
        if w is None:continue
        if sign>0:
            t=witness(q,c,3)
            if t is None:continue
            assert certificate_valid(q,c,3,t)
        else:
            t=next((t for t in range(3,120) if minus_order(q,c,t)),None)
            if t is None or minus_factors(q,c) is not None:continue
        assert p+q==n and certificate_valid(p,b,2,w)
        print('N,p,q,B,C,sign,w,t',n,p,q,b,c,sign,w,t)
        return
    raise ValueError(('no witness',n))


if __name__=='__main__':
    print('lower bounds at parameter changes',check_range())
    selftest()
    sample(4*10**18+6)
    sample(4*10**18+8)
