"""Verify the consecutive even targets above the second-round endpoint."""

import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
first = here.parent / "001"
sys.path.insert(0, str(first))
from r08_verify import allowed_odd_parts, certify_primes, require


def main():
    old = json.loads((first / "r08-certificate.json").read_text())
    extra = json.loads((here / "lead_prefix.json").read_text())
    base = 4 * 10**18
    require(old["base"] == base, "incorrect interval origin")
    require(not (old["lucas"].keys() & extra["lucas"].keys()), "duplicate prime node")
    proved = certify_primes(old["lucas"] | extra["lucas"])
    anchors = old["anchors"] + extra["anchors"]
    require(all(2 < p < base and p in proved for p in anchors), "invalid anchor")
    lo, hi = base + 3_400_686, base + 2**23
    count = (hi - lo) // 2 + 1
    allowed = allowed_odd_parts(hi - min(anchors))
    missing = int.from_bytes(bytes([1]) * count, "little")
    for p in anchors:
        # Byte i of allowed describes the odd number 2*i+1.
        offset = (lo - p - 1) // 2
        missing &= ~(allowed >> (8 * offset))
    require(missing == 0, "at least one uncovered target")
    print(f"first={lo} last={hi} count={count} anchors={len(anchors)}")


if __name__ == "__main__":
    main()
