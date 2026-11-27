"""Verify all even targets from H+2^23+2 through H+2^24, including both endpoints."""
import json
from pathlib import Path
import sys

rounds = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(rounds / '001'))
from r08_verify import allowed_odd_parts, certify_primes, require


def verify():
    base = 4 * 10**18
    start, end = base + 2**23 + 2, base + 2**24
    count = (end - start) // 2 + 1
    anchors, nodes = [], {}
    for relpath in ('001/r08-certificate.json', '007/lead_prefix.json', '008/lead_prefix.json'):
        data = json.loads((rounds / relpath).read_text())
        require(not (nodes.keys() & data['lucas'].keys()), 'repeated Lucas nodes')
        nodes.update(data['lucas'])
        anchors.extend(data['anchors'])
    proved = certify_primes(nodes)
    require(len(set(anchors)) == len(anchors), 'repeated anchor')
    require(all(p in proved and 2 < p < base for p in anchors), 'invalid anchor')
    good = allowed_odd_parts(end - min(anchors))
    missing = int.from_bytes(bytes([1]) * count, 'little')
    for p in anchors:
        missing &= ~(good >> (8 * ((start - p - 1) // 2)))
    require(missing == 0, 'uncovered even target')
    print(start, end, count, len(anchors), len(nodes))


if __name__ == '__main__':
    verify()
