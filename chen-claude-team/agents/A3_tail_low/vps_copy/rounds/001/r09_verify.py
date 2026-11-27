"""Independently replay the r08 finite interval using prime-divisor counts."""
import hashlib
import json
from math import gcd, prod
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_prime_table(table, anchors):
    proved = set()
    for n in sorted(map(int, table)):
        node = table[str(n)]
        if n == 2:
            require(node == {}, "Unexpected certificate for 2")
        else:
            require(n > 2, "Invalid prime")
            factors = node["factors"]
            g = node["g"]
            require(1 < g < n, "Invalid Lucas base")
            require(len({q for q, _ in factors}) == len(factors), "Repeated factor")
            require(all(q in proved and type(e) is int and e >= 1
                        for q, e in factors), "Unproven factor")
            require(prod(q ** e for q, e in factors) == n - 1, "Incomplete factors")
            require(pow(g, n - 1, n) == 1, "Failed Fermat congruence")
            for q, _ in factors:
                require(gcd(pow(g, (n - 1) // q, n) - 1, n) == 1,
                        "Failed order check")
        proved.add(n)
    require(all(p in proved for p in anchors), "Unproven anchor")


def prime_factor_counts(limit):
    # Each prime power q**j dividing n contributes one to Omega(n).
    counts = bytearray(limit + 1)
    for q in range(2, limit + 1):
        if counts[q] == 0:
            power = q
            while power <= limit:
                for multiple in range(power, limit + 1, power):
                    counts[multiple] += 1
                power *= q
    return counts


def main():
    path = Path(__file__).with_name("r08-certificate.json")
    raw = path.read_bytes()
    cert = json.loads(raw)
    base, span, anchors = cert["base"], cert["span"], cert["anchors"]
    require(base == 4 * 10**18 and span == 2**20, "Incorrect interval")
    require(anchors and all(2 <= p < base for p in anchors), "Invalid anchors")
    verify_prime_table(cert["lucas"], anchors)
    counts = prime_factor_counts(base + span - min(anchors))
    by_type = [0, 0, 0]
    for n in range(base + 2, base + span + 1, 2):
        for p in anchors:
            k = counts[n - p]
            if 1 <= k <= 2:
                by_type[k] += 1
                break
        else:
            raise ValueError(f"Missing witness at {n}")
    require(sum(by_type) == span // 2, "Lost endpoint")
    print(f"sha256={hashlib.sha256(raw).hexdigest()}")
    print(f"first={base + 2} last={base + span} evens={sum(by_type)}")
    print(f"anchors={len(anchors)} lucas_nodes={len(cert['lucas'])}")
    print(f"prime_witnesses={by_type[1]} semiprime_witnesses={by_type[2]}")


if __name__ == "__main__":
    main()
