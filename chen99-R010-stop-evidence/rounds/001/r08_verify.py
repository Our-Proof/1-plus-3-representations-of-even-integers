"""Verify the finite Lucas/Chen certificate adjacent to 4 * 10**18, using Python 3."""

import json
from math import gcd, isqrt, prod
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def certify_primes(records):
    proved = set()
    for key in sorted(records, key=int):
        n = int(key)
        node = records[key]
        if n == 2:
            require(node == {}, "malformed base case")
        else:
            require(n > 2 and n % 2 == 1, f"invalid candidate {n}")
            factors = node["factors"]
            require(all(q in proved and e > 0 and type(e) is int for q, e in factors),
                    f"unproved factor for {n}")
            require(prod(q ** e for q, e in factors) == n - 1, f"factorization for {n}")
            g = node["g"]
            require(pow(g, n - 1, n) == 1, f"Fermat check for {n}")
            for q, _ in factors:
                require(gcd(pow(g, (n - 1) // q, n) - 1, n) == 1,
                        f"order check for {n} and {q}")
        proved.add(n)
    return proved


def allowed_odd_parts(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p::p] = bytes(1 + (limit - p * p) // p)
    allowed = prime.copy()
    for p in range(3, isqrt(limit) + 1, 2):
        if prime[p]:
            for q in range(p, limit // p + 1, 2):
                if prime[q]:
                    allowed[p * q] = 1
    return int.from_bytes(allowed[1::2], "little")


def main():
    data = json.loads(Path(__file__).with_name("r08-certificate.json").read_text())
    base, span, anchors = data["base"], data["span"], data["anchors"]
    require((base, span) == (4 * 10**18, 2**20), "unexpected target")
    proved = certify_primes(data["lucas"])
    require(anchors and all(p in proved and 2 < p < base for p in anchors),
            "invalid prime anchor")
    table = allowed_odd_parts(base + span - min(anchors))
    # Byte j denotes N = base + 2 + 2*j.  Its complementary odd value
    # occurs in table byte (base + 1 - p)//2 + j.
    missing = int.from_bytes(bytes([1]) * (span // 2), "little")
    for p in anchors:
        first_index = (base + 1 - p) // 2
        missing &= ~(table >> (8 * first_index))
    require(missing == 0, f"uncovered positions: {missing.bit_count()}")
    print(f"Verified {span // 2} even integers in [{base + 2}, {base + span}] "
          f"using {len(anchors)} prime anchors and {len(proved)} prime nodes.")


if __name__ == "__main__":
    main()
