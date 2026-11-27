"""Upper-bound the total reflected taper of rough bad complements before averaging."""
from fractions import Fraction
from math import ceil
from pathlib import Path
import json
import sys

from r05_average import A, B, CUT, SIEVE_LIMIT, class_data, prime_list, tail

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "007"))
from r02_actual import lower_boxes


def bad_mass(primes):
    upper = sum(tail(primes, CUT, degree, [B], 256)[0] for degree in (3, 4, 5))
    # Layer j counts only genuine three-prime products, a subset of all bad m.
    layers = 16
    saved = 0
    for j in range(1, layers):
        endpoint = (2*(A-2)*j) // (27*layers)
        count = sum(len(prefix)*pairs for prefix, pairs in
                    lower_boxes(endpoint, CUT, 32, primes))
        saved += count
    print("unweighted upper, sum of lower layers:", upper, saved, flush=True)
    return upper - saved // layers


def main():
    mass = bad_mass(prime_list(SIEVE_LIMIT))
    raw = json.loads((here / "r05_lower_masks.json").read_text())
    low = {int(d): int(n) for d, n in raw.items()}
    good = 0
    for d, minimum in low.items():
        count, density, error = class_data(A, B, d)
        per_m = ceil((B-A)*density) + error
        good += max(0, count - mass*per_m//minimum)
    # In each mod-3 group there is one allowed unit class for the prime shift.
    length = 10**12
    common = ceil(Fraction(25*length, 2142)) + 7_100_000_000 + 2*580_000_000
    short = length//2 - sum(mass*common//low[d] for d in (1, 3))
    print("weighted upper, full-window successes, short-window successes:", mass, good, short)


if __name__ == "__main__":
    main()
