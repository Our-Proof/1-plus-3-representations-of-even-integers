"""Construct shared Lucas anchors for consecutive odd parts in the finite-to-tail gap."""
import argparse
from collections import defaultdict
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '009'))
from r07_reuse import probable_filter, sign_cert
from r07_dyadic import check_row
from r07_mixed_reuse import prime_factors

H = 4 * 10**18
LIMIT = 1 << 433
OUTPUT = HERE / 'lead_oddparts.tsv'
COEFFICIENTS = range(7, 32, 2)


def targets():
    return {(c, k): c << k for c in COEFFICIENTS
            for k in range((H//c).bit_length(), ((LIMIT-1)//c).bit_length())}


def generate():
    probable = probable_filter()
    tiny = prime_factors(251)[1:]
    groups = defaultdict(dict)
    for key, n in targets().items():
        groups[(n.bit_length()-1)//16][key] = n
    rows = []
    for group, pending in groups.items():
        top = max(pending.values())
        power = isqrt(top).bit_length()+1
        unit = 1 << power
        assert (unit-1)**2 > top and all(k >= power for c,k in pending)
        bound = min(2**20, (min(pending.values())-3)//unit)
        candidate = bytearray([1])*(bound+1)
        for ell in tiny:
            pos = pow(unit, -1, ell)
            candidate[pos::ell] = bytes((bound-pos)//ell+1)
        used = 0
        for b, allowed in enumerate(candidate):
            if not pending:
                break
            if not allowed or not b:
                continue
            q = b*unit-1
            if not probable(q):
                continue
            lucas = None
            for key, n in list(pending.items()):
                p = n-q
                if not probable(p):
                    continue
                base = sign_cert(p, 1)
                if base is None:
                    continue
                if lucas is None:
                    lucas = sign_cert(q, -1)
                    if lucas is None:
                        break
                    used += 1
                rows.append((*key, power, (p-1)//unit, base, lucas))
                del pending[key]
        if pending:
            raise ValueError(('exhausted shared small coefficients', group, sorted(pending)[:10]))
        print('binary exponent group, new anchor count, cumulative certificates',group,used,len(rows),flush=True)
    return rows


def verify(rows):
    required = targets()
    seen = set()
    for c,k,m,a,w,t in rows:
        key = (c,k)
        assert key in required and key not in seen
        p,q = check_row(c,k,m,a,w,t)
        assert p+q == required[key]
        seen.add(key)
    assert seen == required.keys()
    print('verified odd parts, targets, minimum, maximum',len(COEFFICIENTS),len(seen),
          min(required.values()),max(required.values()),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate', action='store_true')
    if parser.parse_args().generate:
        rows = sorted(generate())
        verify(rows)
        scratch = OUTPUT.with_suffix('.tmp')
        scratch.write_text(''.join(' '.join(map(str,row))+'\n' for row in rows))
        scratch.replace(OUTPUT)
    else:
        verify([tuple(map(int,s.split())) for s in OUTPUT.read_text().splitlines()])
