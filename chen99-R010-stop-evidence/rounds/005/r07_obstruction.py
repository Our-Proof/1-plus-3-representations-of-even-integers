"""CRT obstruction to removing rough triples using only primes up to 641."""
from fractions import Fraction
from math import comb, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "004"))
import r02_triples
import r07_p2

# Count on the half-open interval of evens (A, B]. Both endpoints are even.
length = (r07_p2.B - r07_p2.A) // 2
primes = r07_p2.prime_list(641)[1:]


def survivor_bound(roots, complete, order):
    exact_density = prod(Fraction(p - roots, p) for p in primes[:complete])
    rest = primes[complete:]
    elementary = [Fraction(1)] + [Fraction(0)] * order
    for p in rest:
        for j in range(order, 0, -1):
            elementary[j] += elementary[j - 1] * Fraction(roots, p)
    density = exact_density * sum((-1)**j * e for j, e in enumerate(elementary))
    error = (1 + roots)**complete * sum(roots**j * comb(len(rest), j)
                                        for j in range(order + 1))
    return length * density + (-1)**order * error


if __name__ == "__main__":
    r02_triples.H = r07_p2.A - 3000
    triples = r02_triples.lower_triple_count()
    r07_p2.Z = 3000
    lower, gain = r07_p2.rough_lower(r07_p2.prime_list(3000), {2})
    both = survivor_bound(2, 6, 5)
    targets = survivor_bound(1, 5, 6)
    assert both > 0 and targets > 0
    per_target = (triples * both / targets).__ceil__()
    print("T, rough, gain, max locally compatible triples, excess",
          triples, lower, gain, per_target, per_target - lower)
