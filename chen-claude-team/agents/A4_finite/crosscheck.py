#!/usr/bin/env python3
"""crosscheck.py  (seat A4_finite)

Cross-validation of the extension run (logs/ext_partNN.sum).

 (R) re-runs of selected sub-ranges with gbsieve.exe under DIFFERENT segment sizes, chunk sizes,
     bucket thresholds and thread counts; the 2^30-integer block summaries must be identical;
 (V) selected 2^30-integer blocks are recomputed by the independent program gbverify.exe
     (trial sieve to 2^20 + full 12-base strong-probable-prime test on every survivor +
     scalar Goldbach loop), as 64 sub-blocks of 2^24, aggregated and compared.

The sub-ranges are: the first blocks, the last blocks, the neighbourhoods of the boundaries
between consecutive invocations ("parts"), the block holding the overall record of the least
prime, and pseudo-random interior positions (fixed seed, reproducible).

usage: python crosscheck.py [--rerun-blocks 50] [--nverify-random 2] logs/ext_part01.sum logs/ext_part02.sum ...
writes logs/xc_*.log, logs/xc_*.sum and logs/crosscheck_summary.txt
"""
import os
import random
import subprocess
import sys
import time

import compare_blocks as cb

HERE = os.path.dirname(os.path.abspath(__file__))
BLK = 1 << 30

# name: (segshift, blocksegs, chunksegs, threads, largemul)
CFG = {
    "A": (20, 512, 256, 16, 2),
    "B": (22, 128, 64, 16, 1),
    "C": (21, 256, 96, 12, 4),
    "D": (19, 1024, 512, 16, 2),
}


def run(cmd, outpath):
    t = time.time()
    with open(outpath, "w") as f:
        rc = subprocess.call(cmd, stdout=f, stderr=subprocess.STDOUT, cwd=HERE)
    return rc, time.time() - t


def main():
    argv = sys.argv[1:]
    nrr = 50
    nvr = 2
    files = []
    i = 0
    while i < len(argv):
        if argv[i] == "--rerun-blocks":
            nrr = int(argv[i + 1]); i += 2
        elif argv[i] == "--nverify-random":
            nvr = int(argv[i + 1]); i += 2
        else:
            files.append(argv[i]); i += 1
    parts = [cb.load(f) for f in files]
    allb = [b for p in parts for b in p]
    A, B = allb[0][0], allb[-1][1]
    nblk = (B - A) // BLK
    assert len(allb) == nblk and all(b[1] - b[0] == BLK for b in allb)
    ref = os.path.join(HERE, "logs", "xc_reference_all_parts.sum")
    with open(ref, "w") as f:
        for b in allb:
            f.write("BLK %d %d %d %d %016x %d %d %d\n" % b)
    rng = random.Random(20261126)
    out = open(os.path.join(HERE, "logs", "crosscheck_summary.txt"), "w")

    def say(s):
        print(s, flush=True)
        out.write(s + "\n")
        out.flush()

    say("reference chain: (%d, %d], %d blocks of 2^30" % (A, B, nblk))
    # ---------------- (R) re-runs
    jobs = []
    jobs.append(("first", 0, min(40, nblk), "A"))
    edge = 0
    names = "BCDA"
    k = 0
    for p in parts[:-1]:
        edge += len(p)
        lo = max(0, edge - 30)
        jobs.append(("partboundary%d" % (k + 1), lo, min(nblk, edge + 30) - lo, names[k % 4]))
        k += 1
    jobs.append(("last", max(0, nblk - 40), min(40, nblk), "D"))
    for j in range(4):
        n = min(nrr, nblk)
        s = rng.randrange(0, nblk - n + 1)
        jobs.append(("random%d" % (j + 1), s, n, "ABCD"[(j + 1) % 4]))
    tot_cmp = tot_bad = 0
    covered = set()
    for name, s, n, c in jobs:
        ss, bs, cs, th, lm = CFG[c]
        tag = "xc_rerun_%s_cfg%s" % (name, c)
        start = A + s * BLK
        cmd = [os.path.join(HERE, "gbsieve.exe"), "--start", str(start), "--nblocks", str(n), "--segshift", str(ss), "--blocksegs", str(bs),
               "--chunksegs", str(cs), "--threads", str(th), "--largemul", str(lm), "--sum", os.path.join("logs", tag + ".sum")]
        rc, dt = run(cmd, os.path.join(HERE, "logs", tag + ".log"))
        mine = cb.load(os.path.join(HERE, "logs", tag + ".sum"))
        refd = {(b[0], b[1]): b for b in allb}
        bad = 0
        for b in mine:
            if refd.get((b[0], b[1])) != b:
                bad += 1
                say("   MISMATCH block (%d,%d]: rerun %s  reference %s" % (b[0], b[1], b, refd.get((b[0], b[1]))))
        tot_cmp += len(mine)
        tot_bad += bad
        covered.update(range(s, s + n))
        say("RERUN %-16s cfg %s (segshift=%d blocksegs=%d chunksegs=%d threads=%d largemul=%d): blocks %d..%d  (%d, %d]  rc=%d  compared=%d mismatches=%d  %.1fs" % (
            name, c, ss, bs, cs, th, lm, s, s + n - 1, start, start + n * BLK, rc, len(mine), bad, dt))
        if rc != 0 or len(mine) != n:
            tot_bad += 1
            say("   !! rerun did not finish cleanly")
    say("RERUN TOTAL: %d block comparisons (%d distinct blocks = %.1f%% of the chain), mismatches %d" % (tot_cmp, len(covered), 100.0 * len(covered) / nblk, tot_bad))
    # ---------------- (V) independent verifier
    rec = max(range(nblk), key=lambda i: (allb[i][5], -i))
    vjobs = [("record", rec), ("last", nblk - 1)]
    for j in range(nvr):
        vjobs.append(("random%d" % (j + 1), rng.randrange(0, nblk)))
    vcmp = vbad = 0
    for name, bi in vjobs:
        tag = "xc_verify_%s_blk%d" % (name, bi)
        start = A + bi * BLK
        cmd = [os.path.join(HERE, "gbverify.exe"), str(start), "64", "16777216", "16"]
        rc, dt = run(cmd, os.path.join(HERE, "logs", tag + ".log"))
        fine = cb.load(os.path.join(HERE, "logs", tag + ".log"))
        agg = [0, 0, 0, 0, 0, 0]
        for b in fine:
            agg[0] += b[2]; agg[1] += b[3]; agg[2] = (agg[2] + b[4]) & cb.M64; agg[5] += b[7]
            if b[5] > agg[3]:
                agg[3], agg[4] = b[5], b[6]
        r = allb[bi]
        same = (len(fine) == 64 and fine[0][0] == r[0] and fine[-1][1] == r[1] and tuple(agg) == (r[2], r[3], r[4], r[5], r[6], r[7]))
        vcmp += 1
        vbad += 0 if (same and rc == 0) else 1
        say("VERIFY %-8s block %d (%d, %d]: gbverify rc=%d  primes=%d chk=%016x maxminp=%d at %d gsum=%d  -> %s  %.1fs" % (
            name, bi, r[0], r[1], rc, agg[1], agg[2], agg[3], agg[4], agg[5], "IDENTICAL to gbsieve" if same else "MISMATCH vs %s" % (r,), dt))
    say("VERIFY TOTAL: %d blocks recomputed independently, mismatches %d" % (vcmp, vbad))
    say("CROSSCHECK %s" % ("PASS" if (tot_bad == 0 and vbad == 0) else "FAIL"))
    out.close()
    return 0 if (tot_bad == 0 and vbad == 0) else 1


if __name__ == "__main__":
    sys.exit(main())
