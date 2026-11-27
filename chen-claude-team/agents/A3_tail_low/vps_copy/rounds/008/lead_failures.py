"""Bound exceptional even targets by superlevel sets of reciprocal witness mass."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import prod
from pathlib import Path
import json

primes = (3, 5, 7, 11, 13)
wheel = prod(primes)
full = (1 << len(primes)) - 1


def factors(mask):
    return [p for i, p in enumerate(primes) if mask & (1 << i)]


def sums(length, mass):
    bounds = json.loads(Path(__file__).with_name("r05_lower_masks.json").read_text())
    lower = {d: int(bounds[str(prod(factors(d)))]) for d in range(full+1)}
    # A multiple of 2310 has a P2 witness everywhere in this window.
    possible = [d for d in lower if d & 15 != 15]
    possible.sort(key=lower.get)

    @lru_cache(None)
    def cell_cap(yes, no):
        qs = factors(no)
        density = Fraction(25, 1071 * prod(p-1 for p in factors(yes)))
        for p in qs:
            density *= Fraction(p-2, p-1)
        base = prod(factors(yes))
        if 3 in qs:
            qs.remove(3)
            base *= 3
        error = 0
        for k in range(len(qs)+1):
            for chosen in combinations(qs, k):
                modulus = base * prod(chosen)
                error += 7_100_000_000 + 580_000_000*(modulus-1).bit_length()
        return mass * (length*density + error)

    answer = Fraction(0)
    for j, d in enumerate(possible):
        eligible = possible[:j+1]

        @lru_cache(None)
        def cover(yes, no):
            if not any(s & yes == yes and not s & no for s in eligible):
                return Fraction(0)
            best = cell_cap(yes, no)
            free = full ^ (yes | no)
            while free:
                bit = free & -free
                free -= bit
                best = min(best, cover(yes | bit, no) + cover(yes, no | bit))
            return best

        next_weight = Fraction(1, lower[possible[j+1]]) if j+1 < len(possible) else 0
        difference = Fraction(1, lower[d]) - next_weight
        assert difference >= 0
        answer += difference * cover(0, 0)
        cover.cache_clear()
    failures = answer.numerator // answer.denominator
    return max(0, length//2 - failures)


if __name__ == "__main__":
    # Certified by lead_average.py via three-, four-, and five-factor counts.
    mass = 46_125_954_915_142_256
    for h in (10**16, 10**13, 10**12, 5*10**11, 3*10**11, 2*10**11):
        print(h, sums(h, mass), flush=True)
