#!/usr/bin/env python3
"""compare_blocks.py  (seat A4_finite)

Compare block summaries produced by gbsieve.exe (--sum file) and/or gbverify.exe (stdout).
Both use lines of the form

    BLK a b evens primes chk maxminp argN gsum

File 2 ("reference") may use coarser or equal blocks than file 1; the blocks of file 1 lying
inside a block of file 2 are aggregated (sum of evens/primes/gsum, sum of chk mod 2^64,
max of maxminp with the smallest N attaining it) and then every field is compared.
Blocks of file 2 that are not completely covered by file 1 blocks are reported as SKIPPED
unless --partial is given (then file 2 is the fine file restricted to file 1's coverage: use
the argument order fine coarse).

usage: python compare_blocks.py FINE_OR_EQUAL.sum COARSE_OR_EQUAL.sum [--quiet]
exit code 0 iff at least one block was compared and all compared blocks agree.
"""
import sys

M64 = (1 << 64) - 1


def load(path):
    out = []
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        for line in f:
            t = line.split()
            if len(t) >= 9 and t[0] == "BLK":
                # gbsieve stdout format has an extra block index after BLK and trailing mr=... fields
                if len(t) >= 10 and "=" not in t[9] and len(t[6]) == 16:
                    t = [t[0]] + t[2:]
                a, b, ev, pr = int(t[1]), int(t[2]), int(t[3]), int(t[4])
                chk = int(t[5], 16)
                mx, arg, gs = int(t[6]), int(t[7]), int(t[8])
                out.append((a, b, ev, pr, chk, mx, arg, gs))
    out.sort()
    return out


def main():
    args = [x for x in sys.argv[1:] if not x.startswith("--")]
    quiet = "--quiet" in sys.argv
    if len(args) != 2:
        print(__doc__)
        return 2
    fine, coarse = load(args[0]), load(args[1])
    if not fine or not coarse:
        print("no BLK lines found")
        return 2
    idx = 0
    ncmp = nbad = nskip = 0
    for (a, b, ev, pr, chk, mx, arg, gs) in coarse:
        while idx < len(fine) and fine[idx][0] < a:
            idx += 1
        j = idx
        pos = a
        sev = spr = schk = sgs = 0
        smx, sarg = 0, 0
        while j < len(fine) and fine[j][0] == pos and fine[j][1] <= b:
            fa, fb, fev, fpr, fchk, fmx, farg, fgs = fine[j]
            sev += fev
            spr += fpr
            schk = (schk + fchk) & M64
            sgs += fgs
            if fmx > smx:
                smx, sarg = fmx, farg
            pos = fb
            j += 1
        if pos != b:
            nskip += 1
            continue
        ncmp += 1
        ok = (sev, spr, schk, smx, sarg, sgs) == (ev, pr, chk, mx, arg, gs)
        if not ok:
            nbad += 1
            print("MISMATCH (%d, %d]:\n   file1 %s\n   file2 %s" % (a, b, (sev, spr, "%016x" % schk, smx, sarg, sgs), (ev, pr, "%016x" % chk, mx, arg, gs)))
        elif not quiet:
            print("OK (%d, %d] primes=%d chk=%016x maxminp=%d at %d gsum=%d" % (a, b, pr, chk, mx, arg, gs))
    print("compared %d blocks of %s against %s: %d mismatches, %d reference blocks not covered" % (ncmp, args[1], args[0], nbad, nskip))
    return 0 if (ncmp > 0 and nbad == 0) else 1


if __name__ == "__main__":
    sys.exit(main())
