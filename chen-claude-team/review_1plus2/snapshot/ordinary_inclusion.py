"""Finite upper inclusion--exclusion with a variable stopping rule."""

from dataclasses import dataclass
from functools import cache, lru_cache

from bounds import I, SCALE, ceil_div, log


@cache
def prime_costs(primes):
    logs = tuple(log(p).hi for p in primes)
    suffix = I(1)
    stop = []
    for p in reversed(primes):
        suffix = (suffix * (1 - I(1) / (p - 1))).lower()
        stop.append((I(1) / ((p - 1) * suffix)).hi)
    return logs, tuple(reversed(stop))


@dataclass(frozen=True)
class Prefix:
    prime_index: int
    children: tuple


def choose_prefixes(primes, limit, principal_mass, fixed_fee, log_fee):
    """Choose odd stopping prefixes by a positive main/error objective."""
    logs, stops = prime_costs(primes)

    def fee(log_modulus):
        return fixed_fee + ceil_div(log_fee * log_modulus, SCALE)

    def even(d, phi, log_modulus, index):
        total, gap, accepted = fee(log_modulus), 0, []
        for j in range(index):
            p = primes[j]
            stop_gap = ceil_div(stops[j], phi)
            stop_cost = ceil_div(principal_mass * stop_gap, SCALE)
            next_log = log_modulus + logs[j]
            retain_cost = fee(next_log)
            cap = d * p * (primes[j - 1] if j else 1)
            if cap > limit or retain_cost >= stop_cost:
                total += stop_cost
                gap += stop_gap
                continue
            next_gap, children = 0, []
            next_phi = phi * (p - 1)
            for k in range(j):
                child = primes[k]
                cost, partial_gap, node = even(
                    d * p * child, next_phi * (child - 1), next_log + logs[k], k)
                retain_cost += cost
                if retain_cost >= stop_cost:
                    break
                next_gap += partial_gap
                children.append(Prefix(k, node))
            else:
                total += retain_cost
                gap += next_gap
                accepted.append(Prefix(j, tuple(children)))
                continue
            total += stop_cost
            gap += stop_gap
        return total, gap, tuple(accepted)

    _, gap, children = even(1, 1, 0, len(primes))
    return gap, Prefix(-1, children)


def prefix_terms(primes, root):
    logs, _ = prime_costs(primes)

    def visit(node, parent, sign):
        if node.prime_index < 0:
            divisors = parent
        else:
            j = node.prime_index
            p = primes[j]
            divisors = parent + tuple((f * p, phi * (p - 1), t + logs[j], primitive * (p - 2))
                                      for f, phi, t, primitive in parent)
        yield sign, divisors
        for child in node.children:
            yield from visit(child, divisors, -sign)

    return visit(root, ((1, 1, 0, 1),), 1)


@dataclass(frozen=True)
class PrefixMoments:
    absolute: int
    log_absolute: int
    log_level: int
    primitive: int
    log_primitive: int


@lru_cache(maxsize=128)
def prefix_conductor_moments(primes, root):
    """Return directed absolute conductor mass and its first log moment."""
    summed = {}
    count = 0
    max_log = 0
    for sign, divisors in prefix_terms(primes, root):
        count += 1
        _, phi_d, log_d, _ = divisors[-1]
        max_log = max(max_log, log_d)
        for f, phi_f, log_f, primitive in divisors:
            value = sign * SCALE * phi_f // phi_d
            old = summed[f][0] if f in summed else 0
            summed[f] = (old + value, log_f, phi_f, primitive)
    mass = degree = primitive_mass = primitive_degree = 0
    for value, log_f, phi_f, primitive in summed.values():
        upper = max(-value, value + count)
        mass += upper
        degree += ceil_div(upper * log_f, SCALE)
        weighted = ceil_div(upper * primitive, phi_f)
        primitive_mass += weighted
        primitive_degree += ceil_div(weighted * log_f, SCALE)
    return PrefixMoments(mass, degree, max_log, primitive_mass, primitive_degree)
