"""Direct rational checks for the character weights and windows in the switch."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations
from math import gcd, prod

from bounds import I, SCALE, exp, log
from conductor import admissible_weight_cap, conductor_bin, full_conductor_support
from finite import floor_exp, odd_primes
from folded import head_data, head_profiles, primitive_factors, primitive_power
from ordinary import Cell
from ordinary_inclusion import choose_prefixes, prefix_conductor_moments, prefix_terms
from ordinary_selberg import selberg_dual, square_conductors, squarefree_factors
from spectral import families, ramp_widths, switch_groups, tapered_coefficients


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def squarefree_data(primes):
    modulus = prod(primes)
    phi = prod(p - 1 for p in primes)
    diagonal = Q(prod(p - 2 for p in primes), phi)
    spacing = Q(prod(2 * p - 3 for p in primes), phi * modulus)
    return modulus, phi, diagonal, spacing


def exact_support(block, capacity, side):
    coefficients = defaultdict(Q)
    count = 0
    for chosen in subsets(block):
        left = capacity
        for i, (_, cost) in enumerate(reversed(chosen)):
            checked = i % 2 == side
            if cost > left or (checked and 3 * cost >= left):
                break
            left -= cost
        else:
            count += 1
            coefficient = Q((-1)**len(chosen), prod(p - 1 for p, _ in chosen))
            for conductor in subsets(chosen):
                coefficients[conductor] += coefficient
    return count, coefficients


def check_projectors():
    bounds_checked = 0
    for outer, factors in ((1, (3, 5, 11)), (5, (3, 7)), (11, (5, 7, 13)), (77, (3, 13)), (15, ())):
        modulus, phi, diagonal, spacing = squarefree_data(factors)
        terms = [(prod(d), (-1)**(len(factors) - len(d)) * prod(p - 1 for p in d),
                  prod(p - 3 for p in d)) for d in subsets(factors)]
        for gap in range(250):
            local = prod(Q(int(gap % p == 0)) - Q(1, p - 1) for p in factors)
            expansion = sum(signed for d, signed, _ in terms if gap % d == 0)
            absolute = sum(nonnegative for d, _, nonnegative in terms if gap % d == 0)
            assert local * phi == expansion and abs(local) * phi == absolute
        for low, high in ((3, 67), (17, 129), (53, 197)):
            weights = [(p, Q((-1)**(p % 5) * (p % 7 + 1), 50)) for p in odd_primes(high)
                       if p >= low and gcd(p, modulus * outer) == 1]
            harmonic = sum(a*a for _, a in weights)
            norm_squared = Q(0)
            for p, a in weights:
                for r, b in weights:
                    if (p - r) % outer == 0:
                        norm_squared += a*b * prod(Q(int((p - r) % t == 0)) - Q(1, t - 1)
                                                   for t in factors)
            assert 0 <= norm_squared <= harmonic * (diagonal + Q(high - low, 2 * outer) * spacing)
            bounds_checked += 1
    print(f"Primitive projector and divisor expansion checked on 1250 gaps and {bounds_checked} mean squares")


def check_head():
    block = ((3, 1), (5, 2), (7, 2), (11, 3), (13, 3), (17, 4))
    mods, phis, _, _, _ = head_data(block)
    for d, phi, (c, g) in zip(mods, phis, primitive_factors(block)):
        for k in range(5):
            sigma = Q(k, 4)
            weight = primitive_power(d, phi, c, g, sigma)
            exact = Q(c, phi)**(4 - k) * Q(g, d * phi)**k * SCALE**4
            assert (weight - 1)**4 < exact <= weight**4
    for side in (0, 1):
        for k in range(4, 26):
            _, terms = exact_support(block, k, side)
            for sigma in (Q(0), Q(1)):
                totals = [Q(0)] * 3
                for chosen, coefficient in terms.items():
                    _, phi, diagonal, spacing = squarefree_data(tuple(p for p, _ in chosen))
                    weight = phi * abs(coefficient) * (diagonal if sigma == 0 else spacing)
                    totals[0] += weight
                    totals[1] += weight * sum(j for _, j in chosen)
                    totals[2] += weight * bool(chosen)
                result = head_profiles(block, sigma, side, primitive=True)
                bounds = result[min(k, len(result) - 1)]
                for bound, exact in zip(bounds, totals):
                    assert exact * SCALE <= bound <= exact * SCALE + 2 * sum(phis)
    print("Directed quarter powers and both finite signed head recurrences checked")


def check_bands():
    step, cutoff, capacity = Q(1), 4, 14
    edges = [floor_exp(i * step) for i in range(cutoff + 1)]
    block = tuple((p, next(i for i, edge in enumerate(edges) if edge >= p)) for p in odd_primes(edges[-1]))
    count, coefficients = exact_support(block, capacity, 0)
    bound = full_conductor_support(step, capacity, cutoff)
    assert count == bound.support_count
    exact = defaultdict(lambda: [Q(0), Q(0), Q(0)])
    for chosen, coefficient in coefficients.items():
        if chosen:
            f, phi, diagonal, spacing = squarefree_data(tuple(p for p, _ in chosen))
            index = next(i for i, band in enumerate(bound.bands) if band.lo <= f < band.hi)
            weight = phi * abs(coefficient)
            exact[index][0] += weight
            exact[index][1] += weight * diagonal
            exact[index][2] += weight * spacing
    for i, band in enumerate(bound.bands):
        for observed, expected in zip((band.mass, band.diagonal_mass, band.spacing_mass), exact[i]):
            assert observed.lo <= expected * SCALE <= observed.hi
    print(f"All three band sums checked against {count} exact Rosser coefficients")


def check_deletion():
    block = ((3, 1), (5, 2), (7, 2), (11, 3), (13, 3), (17, 4))

    def moments(terms):
        totals = [Q(0), Q(0)]
        for chosen, coefficient in terms.items():
            if chosen:
                _, phi, diagonal, spacing = squarefree_data(tuple(p for p, _ in chosen))
                totals[0] += phi * abs(coefficient) * diagonal
                totals[1] += phi * abs(coefficient) * spacing
        return totals

    checks = 0
    for side in (0, 1):
        for capacity in (7, 12, 18):
            _, terms = exact_support(block, capacity, side)
            bounds = moments(terms)
            for kept in subsets(block):
                _, remaining = exact_support(kept, capacity, side)
                discount = prod(Q(p - 2, p - 1) for p, j in block if (p, j) not in kept)
                for bound, value in zip(bounds, moments(remaining)):
                    assert discount * value <= bound
                    checks += 1
    print(f"All-prime deletion checked in {checks} exact primitive moments")


def check_transferred_bands():
    step, cutoff, capacity = Q(1), 4, 14
    edges = [floor_exp(i * step) for i in range(cutoff + 1)]
    primes = tuple(odd_primes(edges[-1]))
    block = tuple((p, next(i for i, edge in enumerate(edges) if edge >= p)) for p in primes)
    support = full_conductor_support(step, capacity, cutoff, average=True)
    cap = Q(admissible_weight_cap(primes), SCALE)
    checks = 0
    for omitted in subsets(primes[:6]):
        _, coefficients = exact_support(tuple(item for item in block if item[0] not in omitted), capacity, 0)
        discount = prod(Q(p - 2, p - 1) for p in omitted)
        moments = defaultdict(lambda: [Q(0)] * 4)
        for chosen, coefficient in coefficients.items():
            if not chosen:
                continue
            f, phi, diagonal, spacing = squarefree_data(tuple(p for p, _ in chosen))
            assert phi * abs(coefficient) <= cap
            weight = discount * phi * abs(coefficient)
            key = conductor_bin(f)
            common = gcd(f, 3 * 5 * 7 * 11)
            for group in (0, common):
                totals = moments[key, group]
                totals[0] += weight
                totals[1] += weight * diagonal
                totals[2] += weight * spacing
                totals[3] = max(totals[3], weight / f)
        compared = set()
        for entries in support.averaged_bands:
            key = conductor_bin(int(entries[0].band.lo))
            if len(entries) > 1:
                assert entries[0].common_divisor == 1
            for i, entry in enumerate(entries):
                band = entry.band
                multiplier = 0 if i == 0 else entry.common_divisor
                measured = moments[key, multiplier]
                bounds = (band.mass, band.diagonal_mass, band.spacing_mass, entry.weight_per_modulus)
                assert all(value * SCALE <= bound.hi for value, bound in zip(measured, bounds))
                compared.add((key, multiplier))
                if len(entries) == 1:
                    compared.add((key, entry.common_divisor))
                checks += 1
        assert moments.keys() <= compared
    print(f"Directed transferred bands checked in {checks} cases over 64 prime-deletion patterns")


def check_complementary_windows():
    def fade(x, cap, width):
        return max(0, min(1, (cap + width - x) / width))

    def plateau(x, left, right, widths):
        lower, upper = ramp_widths(widths)
        return min(fade(x, right, upper), fade(-x, -left, lower))

    width = Q(1, 8)
    grid = tuple(Q(j, 4) for j in range(13, 49) if j != 20)
    checked = 0
    for top in (Q(57, 4), Q(75, 4)):
        for transition in (Q(1, 4), Q(3, 2)):
            cell = Cell(top - 1, top, Q(1), 3, 5)
            windows = families(cell, (Q(1, 2), Q(7, 8)), Q(0), transition)
            for q, r, s in combinations_with_replacement(grid, 3):
                if q + r + s > top or r < 5:
                    continue
                if q < 5:
                    orderings = {(q, u, v) for u, v in permutations((r, s))}
                    target = Q(len(orderings), 4)
                else:
                    orderings = set(permutations((q, r, s)))
                    target = Q(len(orderings), 6)
                value = Q(0)
                for first, middle, last in orderings:
                    for row in windows:
                        if not row.q_lo <= first < row.q_hi:
                            continue
                        if q < 5:
                            first_weight = 1
                        else:
                            first_weight = fade(first, row.r_hi, row.transition)
                        middle_weight = fade(middle, row.r_hi, row.transition)
                        assert plateau(middle, row.r_lo, row.r_hi, row.middle_widths(width)) == middle_weight
                        last_weight = plateau(last, row.s_lo, row.s_hi, row.last_widths(width, Q(1)))
                        value += row.factor * first_weight * middle_weight * last_weight
                assert value == target, (q, r, s, top, transition, value, target)
                checked += 1
    print(f"Complementary windows preserve the ordered weight on {checked} exact rational triples")


def check_tapered_coefficients():
    checks = 0
    for first, cap, width in ((Q(4), Q(5), Q(1, 10)), (Q(4), Q(6), Q(1)), (Q(5), Q(7), Q(3, 2))):
        diagonal, spacing = tapered_coefficients(first, cap, width)
        low_primes = floor_exp(first)
        terms = []
        for p in odd_primes(floor_exp(cap + width)):
            if p <= low_primes:
                continue
            exponent = Q(log(p).lo, SCALE)
            ramp = min(1, (cap + width - exponent) / width)
            terms.append((p, I(ramp) * exp(-exponent / 2)))
        assert sum(weight * weight for _, weight in terms).hi <= diagonal.hi
        for modulus in (1, 3, 5, 15, 77, 1155):
            classes = defaultdict(lambda: I(0))
            pairs = I(0)
            for p, weight in terms:
                residue = p % modulus
                pairs += 2 * weight * classes[residue]
                classes[residue] += weight
            assert (modulus * pairs).hi <= spacing.hi
            checks += 1
    print(f"Tapered companion coefficients checked in {checks} direct prime congruence sums")


def check_switch_groups():
    cuts = (Q(1, 5), Q(3, 7), Q(4, 5))
    for top in (Q(57, 4), Q(15), Q(75, 4)):
        cell = Cell(top - 1, top, Q(1), 3, 5)
        for expansion in (Q(0), Q(1, 1000)):
            for refinement in (1, 3, 11):
                groups = tuple(switch_groups(cell, cuts, expansion, Q(1), refinement))
                bins = []
                for _, (first, last), zero_medium in groups:
                    assert first == last if zero_medium else first < last
                    bins.extend(range(first + 1, last + 1))
                assert bins == list(range(cell.z * refinement + 1, cell.y * refinement + 1))
                assert sum(zero for _, _, zero in groups) == (top + expansion > 15)
    print("Aligned switch groups checked across 18 grids and product boundaries")


def check_selberg_conductors():
    checked = 0
    for radius, cutoff in ((11, 11), (21, 13), (31, 19)):
        factors = squarefree_factors(radius, cutoff)
        for taper in (Q(0), Q(1, 2), Q(1)):
            raw = {d: (1 - taper * Q(d, radius)) / prod(p - 2 for p in primes)
                   for d, primes in factors.items()}
            norm = sum(raw.values())
            weights = {d: (-1)**len(primes) * prod(p - 1 for p in primes)
                       * sum(value for m, value in raw.items() if m % d == 0) / norm
                       for d, primes in factors.items()}
            expected = defaultdict(Q)
            for d, left in weights.items():
                for e, right in weights.items():
                    prime_set = tuple(sorted(set(factors[d] + factors[e])))
                    contribution = left * right / prod(p - 1 for p in prime_set)
                    for chosen in subsets(prime_set):
                        expected[prod(chosen)] += contribution * prod(p - 1 for p in chosen)
            computed = square_conductors(factors, selberg_dual(factors, radius, taper))
            for f in computed.keys() | expected.keys():
                direct = expected[f] * SCALE
                bound = computed.get(f, I(0))
                assert bound.lo <= direct <= bound.hi
                checked += 1
            for deleted in subsets((3, 5, 7)):
                survival = prod(Q(p - 2, p - 1) for p in deleted)
                conditional = sum(left * right / prod(p - 1 for p in set(factors[d] + factors[e]))
                                  for d, left in weights.items() for e, right in weights.items()
                                  if all(d % p and e % p for p in deleted))
                assert survival * conditional <= expected[1]
    print(f"Selberg conductor coefficients checked against direct squares in {checked} cases")


def check_pruned_inclusion_exclusion():
    primes = (3, 5, 7, 11, 13, 17)
    checked = 0
    for limit in (60, 345, 3600):
        for fee in (Q(1, 500), Q(1, 50), Q(1, 5)):
            gap, root = choose_prefixes(primes, limit, SCALE, I(fee).hi, I(fee / 8).hi)
            terms = tuple(prefix_terms(primes, root))
            assert all(entries[-1][0] <= limit for _, entries in terms)
            groups = defaultdict(Q)
            ratios = {}
            for sign, entries in terms:
                for f, phi, _, primitive in entries:
                    groups[f] += Q(sign * phi, entries[-1][1])
                    ratios[f] = Q(primitive, phi)
            moments = prefix_conductor_moments(primes, root)
            assert sum(map(abs, groups.values())) * SCALE <= moments.absolute
            assert sum(abs(value) * ratios[f] for f, value in groups.items()) * SCALE <= moments.primitive
            for active in subsets(primes):
                part = prod(active)
                value = sum(sign for sign, entries in terms if part % entries[-1][0] == 0)
                assert value >= int(not active)
                volume = prod(Q(p - 2, p - 1) for p in active)
                expectation = sum(Q(sign, entries[-1][1]) for sign, entries in terms
                                  if part % entries[-1][0] == 0)
                assert 0 <= (expectation / volume - 1) * SCALE <= gap
                checked += 1
    print(f"Pruned inclusion--exclusion checked in {checked} subset and deletion cases")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep Python assertions enabled.")
    check_projectors()
    check_head()
    check_bands()
    check_deletion()
    check_transferred_bands()
    check_complementary_windows()
    check_tapered_coefficients()
    check_switch_groups()
    check_selberg_conductors()
    check_pruned_inclusion_exclusion()
