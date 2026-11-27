#!/usr/bin/env python3
"""
full_verify.py -- lead-run background job for seat A4_finite (option D).

Recompute EVERY 2^30-integer block of the extension chain (E0, E1] with the independent
second implementation gbverify.exe, and compare each block summary with the reference
produced by gbsieve.exe (../logs/xc_reference_all_parts.sum, 4919 blocks).

gbverify is run on 2^24-integer sub-blocks (64 per reference block) exactly as in
crosscheck.py; sub-block lines are aggregated (evens, primes add; checksum adds mod 2^64;
maxminp = max, argN = first N attaining it; gsum adds) and compared field by field.

Resumable: results.tsv gets one line per finished reference block; on restart, finished
blocks are skipped. Runs gbverify at below-normal priority.

usage: python full_verify.py [THREADS=16] [BATCH=20]
outputs (this directory): results.tsv, mismatches.log, driver.log, SUMMARY.txt (when done)
"""
import os, sys, subprocess, time

HERE = os.path.dirname(os.path.abspath(__file__))
A4 = os.path.dirname(HERE)
EXE = os.path.join(A4, "gbverify.exe")
REF = os.path.join(A4, "logs", "xc_reference_all_parts.sum")
SUB = 1 << 24
PER = 64          # sub-blocks per reference block (2^30 / 2^24)
M64 = (1 << 64) - 1


def parse_blk(line):
    t = line.split()
    if len(t) < 9 or t[0] != "BLK":
        return None
    return (int(t[1]), int(t[2]), int(t[3]), int(t[4]), int(t[5], 16), int(t[6]), int(t[7]), int(t[8]))


def load_ref():
    ref = []
    with open(REF) as f:
        for line in f:
            b = parse_blk(line)
            if b:
                ref.append(b)
    for i in range(1, len(ref)):
        if ref[i][0] != ref[i - 1][1]:
            raise SystemExit("reference chain not contiguous at block %d" % i)
    return ref


def done_set(path):
    s = set()
    if os.path.exists(path):
        with open(path) as f:
            for line in f:
                t = line.split("\t")
                if len(t) >= 4 and t[0].isdigit():
                    s.add(int(t[0]))
    return s


def log(msg):
    with open(os.path.join(HERE, "driver.log"), "a") as f:
        f.write(time.strftime("%Y-%m-%d %H:%M:%S ") + msg + "\n")


def main():
    threads = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    batch = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    ref = load_ref()
    n = len(ref)
    if len(sys.argv) > 3:          # testing only: stop after the first MAXBLOCKS reference blocks
        n = min(n, int(sys.argv[3]))
    res_path = os.path.join(HERE, "results.tsv")
    done = done_set(res_path)
    log("start: %d reference blocks, %d already done, threads=%d batch=%d" % (n, len(done), threads, batch))
    flags = getattr(subprocess, "BELOW_NORMAL_PRIORITY_CLASS", 0)
    i = 0
    while i < n:
        if i in done:
            i += 1
            continue
        j = i
        while j < n and j - i < batch and j not in done:
            j += 1
        start = ref[i][0]
        nsub = (j - i) * PER
        t0 = time.time()
        p = subprocess.run([EXE, str(start), str(nsub), str(SUB), str(threads)],
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, creationflags=flags)
        dt = time.time() - t0
        subs = [b for b in (parse_blk(l) for l in p.stdout.splitlines()) if b]
        ok_run = (p.returncode == 0 and len(subs) == nsub)
        with open(res_path, "a") as out, open(os.path.join(HERE, "mismatches.log"), "a") as bad:
            for k in range(i, j):
                r = ref[k]
                part = subs[(k - i) * PER:(k - i + 1) * PER] if ok_run else []
                agg = [0, 0, 0, 0, 0, 0]
                for b in part:
                    agg[0] += b[2]; agg[1] += b[3]; agg[2] = (agg[2] + b[4]) & M64; agg[5] += b[7]
                    if b[5] > agg[3]:
                        agg[3], agg[4] = b[5], b[6]
                same = (len(part) == PER and part[0][0] == r[0] and part[-1][1] == r[1]
                        and tuple(agg) == (r[2], r[3], r[4], r[5], r[6], r[7]))
                status = "OK" if same else ("RUNFAIL" if not ok_run else "MISMATCH")
                out.write("%d\t%d\t%d\t%s\t%d\t%d\t%016x\t%d\n" % (k, r[0], r[1], status, agg[1], agg[3], agg[2], int(dt / (j - i))))
                if not same:
                    bad.write("block %d (%d,%d] %s rc=%d mine=%s ref=%s stderr=%s\n" %
                              (k, r[0], r[1], status, p.returncode, agg, r, p.stderr[-500:].replace("\n", " | ")))
        log("blocks %d..%d  rc=%d  subs=%d/%d  %.1fs" % (i, j - 1, p.returncode, len(subs), nsub, dt))
        for k in range(i, j):
            done.add(k)
        i = j
    # summary
    stat = {}
    maxp = (0, 0)
    with open(res_path) as f:
        for line in f:
            t = line.rstrip("\n").split("\t")
            if len(t) >= 6 and t[0].isdigit():
                stat[int(t[0])] = t[3]
                if t[3] == "OK" and int(t[5]) > maxp[0]:
                    maxp = (int(t[5]), int(t[0]))
    okc = sum(1 for k in range(n) if stat.get(k) == "OK")
    with open(os.path.join(HERE, "SUMMARY.txt"), "w") as f:
        f.write("full independent recomputation of (%d, %d] with gbverify.exe\n" % (ref[0][0], ref[-1][1]))
        f.write("reference blocks: %d   OK: %d   not OK: %d\n" % (n, okc, n - okc))
        f.write("largest least prime among OK blocks: %d (block %d)\n" % maxp)
        f.write("RESULT %s\n" % ("PASS: every block identical to gbsieve" if okc == n else "FAIL: see mismatches.log"))
    log("finished: OK %d / %d" % (okc, n))


if __name__ == "__main__":
    main()
