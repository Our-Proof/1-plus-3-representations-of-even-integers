"""Check the hidden square-class example with bounded memory and one process."""
from fractions import Fraction
from math import gcd, isqrt, prod

R = 493919
H = 4 * 10**18
D = 2 * 10**15
N = 4001000000000576168
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def prime_small(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def log_brackets():
    # log t = j log 2 + 2 atanh((y-1)/(y+1)), with 1<=y<=2.
    def log_reduced(y):
        z = (y - 1) / (y + 1)
        n = 45
        value = sum(2 * z**(2*j+1) / (2*j+1) for j in range(n))
        return value, value + 2*z**(2*n+1) / ((2*n+1)*(1-z*z))

    l2, u2 = log_reduced(Fraction(2))
    lo = Fraction(4283282, 100000)
    hi = Fraction(428334, 10000)
    for x in (H, H+D+210*R):
        j = x.bit_length()-1
        l, u = log_reduced(Fraction(x, 2**j))
        assert lo < j*l2+l <= j*u2+u < hi
    return lo, hi


def gap_certificate(k):
    # Blocks of length R, enumerating the k square residues in sorted order.
    allowed = sorted({j*j % R for j in range(1, k+1)})
    assert len(allowed) == k
    wheel = tuple(gcd(i, 210) == 1 for i in range(210))
    first, last, largest, endpoints, count = None, None, 0, None, 0
    for offset in range(0, 210*R, R):
        for r in allowed:
            n = offset+r
            if not wheel[n % 210]:
                continue
            if first is None:
                first = n
            elif n-last > largest:
                largest, endpoints = n-last, (last, n)
            last = n
            count += 1
    wrap = 210*R+first-last
    assert (count, largest, endpoints, wrap) == (48*k, 834, (23213363, 23214197), 62)
    print('period, population, maximum gap, endpoints, wrap', 210*R, count, largest, endpoints, wrap)


def short_complement_patch():
    bound = 1476
    primes = [p for p in range(2, bound+1) if prime_small(p)]
    bad = set(primes)
    bad.update(p*q for i,p in enumerate(primes) for q in primes[i:])
    squares = {j*j % R for j in range(1,50449)}
    first, last, maximum, blocked = None, None, 0, 0
    for offset in range(-bound*bound-1000, 1001):
        n = N+offset
        if gcd(n,210) != 1 or n % R not in squares:
            continue
        if -offset in bad:
            blocked += 1
            continue
        if first is None:
            first = offset
        else:
            maximum = max(maximum, offset-last)
        last = offset
    assert (len(primes), len(bad), first, last, maximum, blocked) == (
        233, 27494, -2179555, 975, 426, 868)
    print('small-prime and product removal', len(bad), 'interior gap', maximum)


def true_witness():
    # All leaves below 4000 are certified by trial division.
    levels = [
        (16067, 2, (2, 29, 277)),
        (269829199, 3, (2, 3, 3, 3, 311, 16067)),
        (59902082179, 2, (2, 3, 37, 269829199)),
        (3474320766383, 5, (2, 29, 59902082179)),
        (90332339925959, 17, (2, 13, 3474320766383)),
        (N-139, 2, (2, 2, 3, 3691, 90332339925959)),
    ]
    verified = set()
    for n, g, fs in levels:
        assert prod(fs) == n-1 and pow(g,n-1,n) == 1
        for q in set(fs):
            assert q in verified or (q<4000 and prime_small(q))
            assert gcd(pow(g,(n-1)//q,n)-1,n) == 1
        verified.add(n)
    assert prime_small(139)
    print('genuine prime pair', 139, N-139)


def main():
    assert prime_small(R) and R % 4 == 3 and N % (2*R) == 0
    assert gcd(N,210) == 2 and H < N < H+D
    assert all(pow(p, (R-1)//2, R) == 1 for p in PRIMES)
    lo, hi = log_brackets()
    for ps, k, target in [(PRIMES[:4], 50450, 46*10**9), (PRIMES,75441,34*10**9)]:
        w = Fraction(prod(p-1 for p in ps), prod(ps))
        density = w*k/R
        cost = D*max(abs(lo*density-1), abs(hi*density-1)) + 44*2**len(ps)*k
        assert cost < target
        print('wheel, k, smooth moduli cost ceiling', prod(ps), k, -(-cost.numerator//cost.denominator))
    assert Fraction(D,110) + 46*10**9 < 19*10**12 < H/(840*hi)
    assert 50448 < 210*R/(48*hi) < 210*R/(48*lo) < 50450
    assert (48+2421600)*44 < 108*10**6
    assert 19*10**12 > Fraction(D,110) + 46*10**9 + 2*(Fraction(D,R)+1)*44 + 44*27494
    gap_certificate(50448)
    gap_certificate(50450)
    short_complement_patch()
    true_witness()


if __name__ == '__main__':
    main()
