"""Verify the existing r08 anchors through their second failure and the first patch."""

import json
import runpy
from math import isqrt
from pathlib import Path


def main():
    first_round = Path(__file__).resolve().parents[1] / "001"
    helpers = runpy.run_path(str(first_round / "r09_verify.py"))
    require = helpers["require"]
    cert = json.loads((first_round / "r08-certificate.json").read_text())
    base, anchors = cert["base"], cert["anchors"]
    require(base == 4 * 10**18, "Incorrect base")
    helpers["verify_prime_table"](cert["lucas"], anchors)
    second_gap = 3400686
    require(anchors and all(2 < p < base for p in anchors), "Invalid anchors")
    counts = helpers["prime_factor_counts"](base + second_gap - min(anchors))
    gaps = []
    for delta in range(2, second_gap + 1, 2):
        if all(counts[base + delta - p] not in (1, 2) for p in anchors):
            gaps.append(delta)
    require(gaps == [2150952, second_gap], "Unexpected coverage gaps")
    p, q, r = 1301, 96157183, 41598556397
    require(base + gaps[0] == p + q * r, "Incorrect patch")
    for t in (p, q, r):
        require(all(t % d for d in range(2, isqrt(t) + 1)), "Composite patch factor")
    print(f"raw_anchor_failures={gaps} patched_offset={gaps[0]}")
    print(f"covered={second_gap // 2 - 1} last={base + second_gap - 2}")
    print(f"next={base + second_gap}")


if __name__ == "__main__":
    main()
