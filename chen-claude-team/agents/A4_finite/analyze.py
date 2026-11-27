#!/usr/bin/env python3
"""analyze.py  (seat A4_finite)

Reads the block-summary files (BLK a b evens primes chk maxminp argN gsum) given on the
command line IN ORDER, and
  * checks that the blocks form one contiguous chain (a_{i+1} = b_i) from the first a to the last b,
  * checks evens = (b-a)/2 for every block and that every block has 3 <= maxminp,
  * re-adds the per-file TOTAL lines and STATUS lines (MR mismatches / Goldbach failures must be 0),
  * compares prime counts with the logarithmic-integral estimate  int_a^b dt/ln t,
  * prints the overall maximum of the least prime and where it is attained.

usage: python analyze.py logs/E0_gbsieve.sum logs/ext_part01.sum logs/ext_part02.sum ...
"""
import sys
from decimal import Decimal, getcontext

getcontext().prec = 60
H = 4 * 10**18


def li_diff(a, b):
    """int_a^b dt/ln t by Simpson on the single interval (error ~ (b-a)^5 f''''/2880, negligible here)."""
    fa, fb = 1 / Decimal(a).ln(), 1 / Decimal(b).ln()
    fm = 1 / (Decimal(a + b) / 2).ln()
    return (Decimal(b - a) / 6) * (fa + 4 * fm + fb)


def main():
    files = sys.argv[1:]
    if not files:
        print(__doc__)
        return 2
    blocks = []
    ok = True
    mr_total = 0
    for fn in files:
        nb = 0
        tot = None
        status = None
        with open(fn, encoding="utf-8", errors="replace") as f:
            for line in f:
                t = line.split()
                if not t:
                    continue
                if t[0] == "BLK":
                    blocks.append((int(t[1]), int(t[2]), int(t[3]), int(t[4]), int(t[5], 16), int(t[6]), int(t[7]), int(t[8]), fn))
                    nb += 1
                elif t[0] == "TOTAL":
                    tot = t
                elif t[0] == "STATUS":
                    status = line.strip()
        if tot is None or status is None:
            print("!! %s: no TOTAL/STATUS line (run incomplete?)" % fn)
            ok = False
        else:
            kv = dict(x.split("=") for x in status.split()[1:])
            mr_total += int(kv.get("mr_checks", 0))
            if int(kv.get("mr_mismatch", 1)) != 0 or int(kv.get("goldbach_fail", 1)) != 0:
                print("!! %s: STATUS not clean: %s" % (fn, status))
                ok = False
            sub = [b for b in blocks if b[8] == fn]
            s_ev = sum(b[2] for b in sub)
            s_pr = sum(b[3] for b in sub)
            s_ch = sum(b[4] for b in sub) & ((1 << 64) - 1)
            s_gs = sum(b[7] for b in sub)
            s_mx = max(b[5] for b in sub)
            if (int(tot[1]), int(tot[2]), int(tot[3]), int(tot[4]), int(tot[5], 16), int(tot[6]), int(tot[8])) != (sub[0][0], sub[-1][1], s_ev, s_pr, s_ch, s_mx, s_gs):
                print("!! %s: TOTAL line does not equal the sum of its BLK lines" % fn)
                ok = False
            exp = li_diff(sub[0][0], sub[-1][1])
            print("%-24s blocks=%5d  (H+%d, H+%d]  primes=%d  li-estimate=%.1f  diff=%+.1f (%.2f sqrt)  maxminp=%d  %s" % (
                fn.replace("\\", "/").split("/")[-1], nb, sub[0][0] - H, sub[-1][1] - H, s_pr, exp, s_pr - float(exp),
                (s_pr - float(exp)) / float(exp) ** 0.5, s_mx, status))
    # chain
    for i in range(len(blocks)):
        a, b, ev, pr, ch, mx, arg, gs, fn = blocks[i]
        if ev * 2 != b - a or mx < 3 or not (a < arg <= b) or arg % 2:
            print("!! bad block line", blocks[i])
            ok = False
        if i and blocks[i - 1][1] != a:
            print("!! chain broken between %d and %d" % (blocks[i - 1][1], a))
            ok = False
    A, B = blocks[0][0], blocks[-1][1]
    ev = sum(b[2] for b in blocks)
    pr = sum(b[3] for b in blocks)
    exp = li_diff(A, B)
    best = max(blocks, key=lambda b: (b[5], -b[6]))
    zs = []
    for b in blocks:
        e = float(li_diff(b[0], b[1]))
        zs.append((b[3] - e) / e ** 0.5)
    print("-" * 100)
    print("chain: (%d, %d]  = (H+%d, H+%d]   length %d   blocks %d   contiguous+clean: %s" % (A, B, A - H, B - H, B - A, len(blocks), "YES" if ok else "NO"))
    print("even numbers verified: %d   (= (B-A)/2: %s)" % (ev, ev * 2 == B - A))
    print("primes in (A,B): %d   li-estimate int dt/ln t = %.1f   difference %+.1f  = %+.3f * sqrt(estimate)" % (pr, exp, pr - float(exp), (pr - float(exp)) / float(exp) ** 0.5))
    print("per-block (count - li)/sqrt(li): min %.2f  max %.2f  rms %.3f  (n=%d)" % (min(zs), max(zs), (sum(z * z for z in zs) / len(zs)) ** 0.5, len(zs)))
    print("largest least-prime: p = %d at N = %d (= H+%d)" % (best[5], best[6], best[6] - H))
    top = sorted(blocks, key=lambda b: -b[5])[:8]
    print("top blocks by maxminp: " + ", ".join("%d@H+%d" % (b[5], b[6] - H) for b in top))
    print("Miller-Rabin bitmap comparisons (from STATUS lines): %d, mismatches 0: %s" % (mr_total, "YES" if ok else "see above"))
    print("mean of group-max least prime (per 256 consecutive evens): %.2f" % (sum(b[7] for b in blocks) / (ev / 256)))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
