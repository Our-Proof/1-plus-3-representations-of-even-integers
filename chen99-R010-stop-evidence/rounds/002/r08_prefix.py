"""Recheck the patched contiguous prefix through the next fixed-anchor miss."""

import json
import sys
from hashlib import sha256
from math import isqrt
from pathlib import Path

previous = Path(__file__).resolve().parent.parent / "001"
sys.path.insert(0, str(previous))
import r08_verify as original


def main():
    raw = (previous / "r08-certificate.json").read_bytes()
    original.require(sha256(raw).hexdigest() ==
                     "5a981ad5d81b52db4a7b7d4dce8527b78ec6e2da772f4a4da273cff52280a29b",
                     "unexpected first-round certificate")
    cert = json.loads(raw)
    B, anchors = cert["base"], cert["anchors"]
    proved = original.certify_primes(cert["lucas"])
    original.require(all(2 < p < B and p in proved for p in anchors), "anchor")
    patch, stop = 2150952, 3400686
    table = original.allowed_odd_parts(stop + B - min(anchors))
    missing = int.from_bytes(bytes([1]) * (stop // 2), "little")
    for p in anchors:
        missing &= ~(table >> (8 * ((B + 1 - p) // 2)))
    first_missing = 1 << (8 * (patch // 2 - 1))
    next_missing = 1 << (8 * (stop // 2 - 1))
    original.require(missing == first_missing | next_missing, "anchor coverage")
    p, q, r = 1301, 96157183, 41598556397
    original.require(B + patch == p + q * r, "patch identity")
    for t in (p, q, r):
        original.require(t >= 2 and all(t % d for d in range(2, isqrt(t) + 1)),
                         "patch primality")
    print(f"verified={stop // 2 - 1} last={B + stop - 2} next={B + stop}")


if __name__ == "__main__":
    main()
