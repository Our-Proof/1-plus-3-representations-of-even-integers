"""Fourth-root order certificate that an odd addend is prime or semiprime."""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import gcd, isqrt, prod
from lead_fixed_cubic import prime_base
from lead_fixed_wheel import sieve_bounds
from lead_primitive_wheel import finite_bound
from lead_cubic_goldbach import certificate_valid, least_power, witness
from lead_smooth23 import probable_filter, trace


def cubic_root(s,t,v,limit):
    """An integer root in [-limit,limit], splitting at the forward differences."""
    def value(x):
        return ((x-s)*x+t)*x-v
    # 12(P(x+1)-P(x)) = (6*x+3-2*s)^2-discriminant.
    offset=3-2*s
    disc=offset*offset-12*(1-s+t)
    pieces=[(-limit,limit,1)]
    if disc>0:
        h=isqrt(disc-1)
        a=-((h+offset)//6)
        b=(h-offset)//6
        if a<=b:
            pieces=[(-limit,min(a,limit),1),
                    (max(-limit,a),min(limit,b+1),-1),
                    (max(-limit,b+1),limit,1)]
    for lo,hi,sign in pieces:
        if lo>hi or sign*value(lo)>0 or sign*value(hi)<0:
            continue
        while lo<hi:
            mid=(lo+hi)//2
            if sign*value(mid)<0:lo=mid+1
            else:hi=mid
        if value(lo)==0:return lo
    return None


def lifts(residue,f,bound):
    start=-bound+(residue+bound)%f
    return range(start,bound+1,f)


def three_factors(m,f,sign):
    """Find a triple with each factor congruent to 1 or -1 modulo f."""
    assert m>=3 and sign in (-1,1) and f>=3 and (m-sign)%f==0 and m<(f-1)**4
    k=(sign*m-1)//f
    limit=f-2
    for s in lifts(k,f,3*limit):
        second=(k-s)//f
        for t in lifts(second,f,3*limit):
            v=(second-t)//f
            if not 0<abs(v)<=limit:continue
            root=cubic_root(s,t,v,limit)
            if root is None or root==0:continue
            # The remaining roots have sum s-root and product v/root.
            assert v%root==0
            total=s-root
            disc=total*total-4*(v//root)
            if disc<0:continue
            h=isqrt(disc)
            if h*h!=disc or (total+h)%2:continue
            roots=[root,(total+h)//2,(total-h)//2]
            factors=tuple(sorted(abs(1+f*u) for u in roots))
            if factors[0]>1 and prod(factors)==m:
                return factors
    return None


def certify_p2(m,f,sign,w,base=3):
    # m and all its prime factors are odd, so divisibility of ell +/- 1
    # by the odd smooth part f automatically gives divisibility by 2*f.
    if (sign not in (-1,1) or m<3 or m%2==0 or base<3 or not prime_base(base)
            or f<base or (m-sign)%(2*f) or m>=(2*f-1)**4):
        return False
    c=f
    while c%base==0:c//=base
    if c!=1:return False
    if sign==1:
        valid=pow(w,m-1,m)==1 and gcd(pow(w,(m-1)//base,m)-1,m)==1
    else:
        valid=(gcd(w*w-4,m)==1 and trace(w,m+1,m)==2 and
               gcd(trace(w,(m+1)//base,m)-2,m)==1)
    return valid and three_factors(m,2*f,sign) is None


def split_small(m,probable,small_primes):
    # An order test can miss a true semiprime whose factor is not +/-1 mod f.
    # Return an independently proved factorization for these ordinary cofactors.
    for r in small_primes:
        if m%r:continue
        q=m//r
        if q==1 or not probable(q):return None
        if q < 2**40:
            return (r,q) if prime_base(q) else None
        # A fully known part of q-1 can certify a larger cofactor without
        # factoring the unknown residual. Separate bases prove each prime power.
        rem=q-1
        support=[]
        for ell in small_primes:
            if rem%ell:continue
            support.append(ell)
            while rem%ell==0:rem//=ell
        if 1<rem<2**32 and prime_base(rem):
            support.append(rem)
            rem=1
        f=(q-1)//rem
        if f*f<=q:return None
        for ell in support:
            if not any(pow(a,q-1,q)==1 and gcd(pow(a,(q-1)//ell,q)-1,q)==1
                       for a in range(2,48)):
                return None
        return r,q
    return None


def selftest():
    # Compare the cubic isolator against a literal root search, including
    # cubics with coincident integer roots and nonmonotone transition ties.
    for s,t,v in product(range(-8,9),repeat=3):
        found=cubic_root(s,t,v,9)
        exact=[u for u in range(-9,10) if ((u-s)*u+t)*u==v]
        assert (found in exact if exact else found is None)
    # All possible triples over the tested range, including repeated factors.
    for f in (3,5,9,11,27):
        cap=min(65000,(f-1)**4)
        # If the product is below cap and each factor >=f-1, each individual
        # factor is <= (cap-1)/(f-1)^2.
        atoms=[v for v in range(2,(cap-1)//(f-1)**2+1) if v%f in (1,f-1)]
        triples={a*b*c for a,b,c in combinations_with_replacement(atoms,3)
                 if a*b*c<cap}
        for sign in (-1,1):
            for m in range(f+sign,cap,f):
                if m<3:continue
                result=three_factors(m,f,sign)
                assert (result is not None)==(m in triples),(f,m,result)
    print('all cubic roots and signed triple comparisons passed')


def check_primitive_cover():
    k=32301116
    end=4*10**18-1
    for i,j in ((21,10),(22,10),(22,11)):
        b,c=2**i,3**j
        x,y,length=b**3-1,(c-1)**4-1,k*b*c
        assert min(x,y)-2>=length
        assert length+5<=end+1<=x+y-length+1
        end=x+y-length+1
    assert end**5>=(7*k)**12
    # The whole-target rule gives at least N^(5/12)/7 positions for N>=H.
    # Bound N-5 >= .99 N, C <= 3*1.01*N^(1/4), and pay one for the floor.
    assert (Fraction(99,606)-Fraction(1,7))*100>1
    z=499
    primes,bounds=sieve_bounds(z,(5005,1485,70510))
    assert (1<<(130*5))>=(7*10**9)**12
    for length,bits in ((k,130),(10**9,600)):
        row=finite_bound(primes,bounds,length,bits,z)
        assert row[-1]>=22648
        print('K, exponent, divisor count, rough lower, loss, primitive lower',
              length,bits,*row,flush=True)
    small=[p for p in range(5,z+1) if prime_base(p)]
    first=503
    assert prime_base(first) and all(not prime_base(p) for p in range(z+1,first))
    density=prod(Fraction(p-2,p) for p in small)
    assert (2*first)**7<=first*(first-1)**7
    # 5/12-1/7=23/84. This covers all N>=2^600 by complete inclusion-exclusion.
    assert (1<<(600*23))*density.numerator**84>=(14*3**len(small)*density.denominator)**84
    assert 3**len(small)>=22648
    print('three-rectangle end, small-prime count',end,len(small))


def prime_summand_bound():
    # BMOR Theorem 1.9: for f=59049 the theta bound applies up to 10^11.
    f=3**10
    x=10**11
    power=term=Fraction(1)
    log_hi=Fraction(2533,100)
    for k in range(1,100):
        term *= log_hi/k
        power += term
    assert power>x and 316228**2>x
    count=(Fraction(x,39366)-Fraction(2072,1000)*316228)/log_hi
    guaranteed=-(-count.numerator//count.denominator)
    assert (f-1)**4<2**64 and guaranteed-63==74357
    print('upper N, prime addends after removing divisors',(f-1)**4,guaranteed-63)


def extended_examples():
    r=99991
    upper=(2*r-1)**4
    assert prime_base(r) and upper.bit_length()==71
    x=10**11
    count=(Fraction(x,r-1)-Fraction(2072,1000)*316228)/Fraction(2533,100)
    guaranteed=-(-count.numerator//count.denominator)
    assert guaranteed==13616 and guaranteed-70==13546
    print('odd-modulus finite bound',upper,'primitive prime addends',guaranteed-70)
    p=4499597
    assert prime_base(p)
    rows=[(35997359947,35997359947,1,613043853499733997973),
          (35997959891,36196941983,-1,1072897779230110944108)]
    for a,b,sign,w in rows:
        m=a*b
        assert prime_base(a) and prime_base(b) and (r-1)**4<m and p+m<=upper
        assert certify_p2(m,r,sign,w,base=r) and gcd(p,m)==1
        assert (p+m)%r!=1 if sign==1 else (p+m)%r==1
        print('odd-modulus exact witness',p+m,p,m,a,b,sign,w)


def order_sanity():
    # Every accepted odd m must have at most two prime factors. For primes
    # m in a signed class the required local group contains a full order.
    for r in (3,5,7,11):
        for f in (r,r*r):
            for m in range(3,260,2):
                if (m%f not in (1,f-1)) or m>=(2*f-1)**4:continue
                sign=1 if m%f==1 else -1
                accepted=any(certify_p2(m,f,sign,w,r) for w in range(m))
                if prime_base(m):assert accepted,(m,f,sign)
                if accepted:
                    rem=m;omega=0
                    for a in range(2,isqrt(m)+1):
                        while rem%a==0:rem//=a;omega+=1
                    assert 1<=omega+(rem>1)<=2
    print('odd prime-power order tests through 259 passed')


def factor_examples():
    p,b,f,w=4000000000003145729,2**21,3**10,3
    # Generate witnesses with known factors. The P2 verifier receives only
    # the product, the smooth part, the sign and the order witness.
    rows=[(1997037181,1997037181,1,2431288067966263578),
          (1997037181,2014751881,1,1994596482802958086),
          (1995974297,2013570901,-1,3001367740037980477)]
    assert certificate_valid(p,b,2,w)
    for r,s,sign,t in rows:
        q=r*s
        assert prime_base(r) and prime_base(s) and f**3<q<(f-1)**4
        assert certify_p2(q,f,sign,t)
        print('certified N,p,q and independent factors',p+q,p,q,r,s)


def sample(n):
    if n<4 or n%2:raise ValueError('expected even N')
    b=least_power(2,n)
    c=3
    while (c-1)**4<=n:c*=3
    sign=-1 if n%3==1 else 1
    small_primes=[r for r in range(2,1000) if prime_base(r)]
    start=(sign+c*((n-1-sign)*pow(c,-1,b)%b))%(b*c)
    probable=probable_filter()
    for k,q in enumerate(range(start,n-2,b*c)):
        p=n-q
        if q<3 or gcd(q,p)>1 or not probable(p):continue
        w=witness(p,b,2)
        if w is None:continue
        prime_like=probable(q)
        if not prime_like:
            factors=split_small(q,probable,small_primes)
            if factors:
                assert prod(factors)==q and certificate_valid(p,b,2,w)
                print('N,p,q,two proved factors,k',n,p,q,*factors,k)
                return
        for t in range(2,100 if prime_like else 8):
            if certify_p2(q,c,sign,t):
                assert certificate_valid(p,b,2,w) and p+q==n
                print('N,p,q,B,C,sign,w,t,k',n,p,q,b,c,sign,w,t,k)
                return
    raise ValueError('no certified pair')


if __name__=='__main__':
    from sys import argv
    if len(argv)==1:
        selftest()
        factor_examples()
        extended_examples()
        order_sanity()
        prime_summand_bound()
        check_primitive_cover()
    else:
        for arg in argv[1:]:sample(int(arg))
