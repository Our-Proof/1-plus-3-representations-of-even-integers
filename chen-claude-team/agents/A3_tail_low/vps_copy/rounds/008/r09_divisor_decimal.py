"""Independent, directed Decimal certificate for prime-cofactor Chen representations."""
from collections import Counter
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN
from math import gcd, isqrt

BASE = 4 * 10**18
LOW, HIGH = BASE + (1 << 23) + 2, 401 * 10**16
CAP = 10**6
MODULI = (2310, 170170, 102102, 72930, 2730)
W = 3*5*7*11*13
near = Context(prec=32, rounding=ROUND_HALF_EVEN)
down = Context(prec=32, rounding=ROUND_FLOOR)
up = Context(prec=32, rounding=ROUND_CEILING)
ONE = Decimal(1)


def cofactor_primes(limit):
    # Odd index i denotes the candidate 2*i+1, so the largest n here is limit-1.
    bits = bytearray([1]) * (limit//2)
    bits[0] = 0
    for n in range(3, isqrt(limit-1)+1, 2):
        if bits[n//2]:
            start = n*n//2
            bits[start::n] = bytes(len(range(start,len(bits),n)))
    yield 2
    for i, flag in enumerate(bits):
        if flag:
            yield 2*i+2


def approximate(x, coefficient, lower):
    # Context.ln is correctly rounded to nearest, independently of its context
    # direction. The adjacent decimal on each side encloses the real logarithm.
    x = Decimal(x)
    center = near.ln(x)
    ctx = down if lower else up
    log_bound = near.next_plus(center) if lower else near.next_minus(center)
    u = ctx.divide(ONE,log_bound)
    correction = ctx.add(ONE,ctx.multiply(coefficient,u))
    factor = ctx.add(ONE,ctx.multiply(u,correction))
    return ctx.multiply(ctx.multiply(x,u),factor)


def main():
    groups = Counter()
    removed = Counter()
    weak, sharp, kept = 0, 0, 0
    for c in cofactor_primes(CAP):
        exclusions = tuple(d for d in MODULI if c%d==0)
        if exclusions:
            removed[exclusions] += 1
            continue
        x, y = (LOW-1)//c, HIGH//c
        assert x > 2953652287 and x>CAP
        lower = approximate(y,Decimal(2),True)
        upper = approximate(x,Decimal('2.334'),False)
        soft = int(lower.to_integral_value(rounding=ROUND_FLOOR))-int(upper.to_integral_value(rounding=ROUND_CEILING))
        hard = int(lower.to_integral_value(rounding=ROUND_CEILING))-int(upper.to_integral_value(rounding=ROUND_FLOOR))
        assert 0<soft<=hard
        kept += 1
        weak += soft
        sharp += hard
        groups[gcd(c,W)] += hard
    print('accepted coefficients',kept,'excluded',sum(removed.values()))
    print('exclusion signatures',sorted(removed.items()))
    print('weaker and sharper integer totals',weak,sharp)
    print('after entire 257-point stand-alone subtraction',weak-257,sharp-257)
    print('five common masks',[(d,groups[d]) for d in (1,3,5,7,15)])
    assert sum(groups.values())==sharp


if __name__=='__main__':
    main()
