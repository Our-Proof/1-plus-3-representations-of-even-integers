"""Extend the finite chain; factor a whole Lucas level in one subprocess."""
from collections import Counter
from math import gcd
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '009'))
import lead_blocks as original

START = 4 * 10**18 + 2**29
BLOCKS = 32
DEST = HERE / 'lead_blocks_next.json'


def lucas_levels(anchors):
    nodes = {'2': {}}
    todo = set(anchors) - {2}
    while todo:
        numbers = sorted(todo)
        packet = ''.join(f'{n-1}\n' for n in numbers)
        output = subprocess.run(['factor'], input=packet, text=True,
                                capture_output=True, check=True).stdout
        rows = output.splitlines()
        if len(rows) != len(numbers):
            raise ValueError('incomplete factor output')
        todo = set()
        for n, row in zip(numbers, rows):
            raw, primes = row.split(':')
            assert int(raw) == n - 1
            factors = sorted(Counter(map(int, primes.split())).items())
            witness = next(w for w in range(2, n) if pow(w, n-1, n) == 1
                           and all(gcd(pow(w, (n-1)//q, n)-1, n) == 1 for q, _ in factors))
            nodes[str(n)] = {'g': witness, 'factors': factors}
            todo.update(q for q, _ in factors)
        todo.difference_update(map(int, nodes))
    return nodes


def main(build, following=False):
    previous = DEST if following else HERE / 'lead_blocks.json'
    output = HERE / 'lead_blocks_following.json' if following else DEST
    start = START + BLOCKS * original.WIDTH if following else START
    count = 2 * BLOCKS if following else BLOCKS
    former = json.loads(previous.read_text())
    assert former['start'] + former['width'] * len(former['blocks']) == start
    original.START, original.BLOCKS = start, count
    bits = original.complementary_bits()
    if build:
        original.certificate = lucas_levels
        data = original.generate(bits)
        original.verify(data, bits)
        pending = output.with_suffix('.tmp')
        pending.write_text(json.dumps(data, separators=(',', ':')) + '\n')
        pending.replace(output)
    original.verify(json.loads(output.read_text()), bits)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate', action='store_true')
    parser.add_argument('--following', action='store_true',
                        help='check the next 64 blocks after the 32-block certificate')
    args = parser.parse_args()
    main(args.generate, args.following)
