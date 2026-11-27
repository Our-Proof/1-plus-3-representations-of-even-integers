"""Verify the quotient classes and two Pocklington certificates using integer arithmetic."""
from math import gcd, isqrt, prod

M = 2_473_579_378_270
A, B = 4*10**18, 401*10**16
Q = (43,47,53,59,61,67,71,73,79,83)
# (prime p, known prime factor of N-p-1 with proof base)
certificates = {
    1_618_090: (461, [(2,7),(7,2),(11,2),(137,2),(587,2),(11489,2)]),
    1_619_432: (1237, [(2,2),(3,2),(53,2),(479,2),(577,2),(29753,2)]),
}

def trial_prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def verify():
    assert M == prod(q for q in range(2,38) if q!=3 and trial_prime(q))
    ks = [k for k in range(-(-A//M), B//M+1) if k%3]
    exceptions = {k for k in ks if sum(k%q==0 for q in Q)>2}
    assert exceptions == set(certificates) and len(ks)==2695
    for k,(p,rows) in certificates.items():
        n = k*M-p
        assert trial_prime(p)
        factors = [q for q,a in rows]
        assert len(factors)==len(set(factors)) and all(map(trial_prime,factors))
        F = prod(factors)
        assert (n-1)%F==0 and F*F>n
        for q,a in rows:
            assert pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//q,n)-1,n)==1
        print(k*M,p,n,F)
    print('class size, number of exceptions:', len(ks),len(exceptions))

if __name__=='__main__':
    verify()
