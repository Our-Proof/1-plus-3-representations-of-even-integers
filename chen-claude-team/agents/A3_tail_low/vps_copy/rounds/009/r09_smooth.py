"""Independent companion-matrix verification for three mixed-factor paired certificates."""
from math import gcd, isqrt, prod

EXAMPLES=(
    (2*3**40, {3:21}, 80, 7, 8),
    (6**26, {2:14,3:14}, 71, 15, 9),
    (10**21, {2:11,5:11}, 163, 3, 5),
)
IDENTITY=(1,0,0,1)


def matrix_product(left,right,modulus):
    a,b,c,d=left
    e,f,g,h=right
    return ((a*e+b*g)%modulus,(a*f+b*h)%modulus,
            (c*e+d*g)%modulus,(c*f+d*h)%modulus)


def matrix_power(t,k,modulus):
    power=(t,-1,1,0)
    result=IDENTITY
    while k:
        if k%2:
            result=matrix_product(result,power,modulus)
        power=matrix_product(power,power,modulus)
        k//=2
    return result


def trial_prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def verify(n,factors,a,w,t):
    assert factors and all(trial_prime(s) and e>=1 for s,e in factors.items())
    m=prod(s**e for s,e in factors.items())
    p=a*m+1
    q=n-p
    assert min(p,q)>2 and n%m==0 and (m-1)**2>n
    assert (p-1)%m==(q+1)%m==0
    assert gcd(t*t-4,q)==1 and pow(w,p-1,p)==1
    terminal=matrix_power(t,q+1,q)
    # For these three instances even the complete matrix is the identity.
    # The general lemma requires only trace = 2 modulo q.
    assert terminal==IDENTITY
    rows=[]
    for s in factors:
        residue=pow(w,(p-1)//s,p)
        partial=matrix_power(t,(q+1)//s,q)
        trace=(partial[0]+partial[3])%q
        assert gcd(residue-1,p)==gcd(trace-2,q)==1
        rows.append((s,residue,trace))
    assert pow(t*t-4,(q-1)//2,q)==q-1
    print(n,m,p,q,(m-1)**2-n,rows)


def mixed_sign_example():
    q=53*109
    t=3
    assert matrix_power(t,q+1,q)==IDENTITY
    for s in (2,3):
        partial=matrix_power(t,(q+1)//s,q)
        assert gcd(partial[0]+partial[3]-2,q)==1
    for r,expected in [(53,52),(109,1)]:
        assert trial_prime(r) and pow(t*t-4,(r-1)//2,r)==expected
        assert matrix_power(t,54,r)==IDENTITY
        for s in (2,3):
            assert matrix_power(t,54//s,r)!=IDENTITY
    assert matrix_power(6,3,7)==IDENTITY and matrix_power(6,1,7)!=IDENTITY
    assert matrix_power(3,8,7)==IDENTITY and matrix_power(3,4,7)!=IDENTITY
    print('mixed local signs:',q,'orders at 53 and 109:',54,54)


if __name__=='__main__':
    for row in EXAMPLES:
        verify(*row)
    mixed_sign_example()
