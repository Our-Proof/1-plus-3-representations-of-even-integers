"""Certify dyadic neighbors using p + r*q with an admissible small multiplier."""
import argparse
from pathlib import Path

from lead_smooth23 import minus, plus, probable_filter
from r07_reuse import jacobi

HERE = Path(__file__).resolve().parent
DEST = HERE / 'lead_dyadic_neighbors.tsv'
OFFSETS = tuple(u for u in range(-24, 25, 2) if u)
MULTIPLIERS = (1, 3, 5, 7, 11, 13, 17, 19, 23)


def decompositions(a, u):
    return [(r, e, s) for r in MULTIPLIERS for e in (-1, 1) for s in (-1, 1)
            if e + r*s == u and (r == 1 or (pow(2, a, r) + u) % r)]


def certificate(n, sign):
    if sign == 1:
        return next((w for w in range(2, 160) if jacobi(w, n) == -1
                     and plus(n, 2, w)), None)
    return next((t for t in range(3, 160) if jacobi(t*t-4, n) == -1
                 and minus(n, 2, t)), None)


def verify(rows, first, last):
    expected = {(a, u) for a in range(first, last+1) for u in OFFSETS if decompositions(a, u)}
    found = set()
    for a, u, r, e, s, i, d, w, t in rows:
        if (a, u) in found or (a, u) not in expected or (r, e, s) not in decompositions(a, u):
            raise ValueError(('invalid decomposition or duplicate', a, u))
        if not 1 <= i <= a or d <= 0:
            raise ValueError(('invalid divisor', a, u))
        unit = 1 << i
        n = (1 << a) + u
        q = d*unit + s
        p = n-r*q
        if min(p, q) <= 2 or (unit-1)**2 <= n or (p-e) % unit:
            raise ValueError(('order or size', a, u))
        for value, sign, witness in ((p, e, w), (q, s, t)):
            valid = plus(value, 2, witness) if sign == 1 else minus(value, 2, witness)
            if not valid:
                raise ValueError(('invalid order witness', a, u, value))
        found.add((a, u))
    if found != expected:
        raise ValueError(('missing targets', len(expected-found)))
    print('verified positions off center', len(rows), 'exponents', first, last, flush=True)


def generate(first, last):
    probable = probable_filter()
    rows = []
    panels = {}
    for a in range(first, last+1):
        # Round up to share the small primes d*2^i +/- 1 among nearby exponents.
        i = 4*((a//2+2+3)//4)
        panels.setdefault(i, []).extend((a, u) for u in OFFSETS if decompositions(a, u))
    for i, keys in panels.items():
        unit = 1 << i
        for s in (-1, 1):
            pending = {(a, u): [(r, e) for r, e, side in decompositions(a, u) if side == s]
                       for a, u in keys}
            # A single sign of q suffices. Prefer the smaller multiplier r.
            pending = {key: choices for key, choices in pending.items()
                       if choices and min(decompositions(*key))[2] == s}
            for d in range(1, 1 << 19):
                if not pending:
                    break
                q = d*unit+s
                if not probable(q):
                    continue
                t = None
                for (a, u), choices in list(pending.items()):
                    for r, e in choices:
                        p = (1 << a)+u-r*q
                        if p <= 2 or not probable(p):
                            continue
                        if t is None:
                            t = certificate(q, s)
                            if t is None:
                                break
                        w = certificate(p, e)
                        if w is not None:
                            rows.append((a, u, r, e, s, i, d, w, t))
                            del pending[a, u]
                            break
            if pending:
                raise ValueError(('anchor search exhausted', i, len(pending)))
        print('completed dyadic divisor', i, 'targets', len(rows), flush=True)
    return sorted(rows)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--generate', action='store_true')
    ap.add_argument('--sample', action='store_true')
    args = ap.parse_args()
    first, last = (62, 63) if args.sample else (62, 382)
    if args.generate or args.sample:
        rows = generate(first, last)
        verify(rows, first, last)
        if not args.sample:
            pending = DEST.with_suffix('.tmp')
            pending.write_text(''.join(' '.join(map(str, row))+'\n' for row in rows))
            pending.replace(DEST)
    else:
        verify([tuple(map(int, line.split())) for line in DEST.read_text().splitlines()], first, last)
