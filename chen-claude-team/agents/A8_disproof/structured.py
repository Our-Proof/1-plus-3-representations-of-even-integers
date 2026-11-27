"""A8 task 4(c): w(N) on structured families of even N inside the gap [4.000000002e18, e^222).

Families: 2^k and 2^k+2j; 10^d and 10^d+2j; c*P# (primorial multiples) and c*P#+2j; n! and n!+2j;
N = 2q (q prime); N = 0 mod 30030; N = 2u with gcd(u,15015)=1.
For every N: w(N), t = number of sieve-surviving (no prime factor <= 500) anchors below w that are composite,
U = -t*ln(1 - mert/ln N)  (under the independent model U is ~Exp(1): P(U >= u) = e^-u).

Usage: python structured.py [procs]   -> structured_table.txt, structured_results.json
"""
import json, math, random, sys, time
from math import log, prod
from multiprocessing import Pool
from common import Shield, primes_upto, is_prp, exp222_floor

GAP_LO = 4000000002231369730
E222 = exp222_floor()
OFFS = [2 * j for j in range(-8, 9) if j]


def gen(family):
    name = family[0]
    if name == "2^k":
        for k in range(62, 321):
            yield 1 << k
    elif name == "2^k+2j":
        for k in range(62, 321):
            for o in OFFS:
                yield (1 << k) + o
    elif name == "10^d":
        for d in range(19, 97):
            yield 10**d
    elif name == "10^d+2j":
        for d in range(19, 97):
            for o in OFFS:
                yield 10**d + o
    elif name in ("c*P#", "c*P#+2j"):
        P = 1
        for p in primes_upto(240):
            P *= p
            for c in range(1, 31):
                if name == "c*P#":
                    yield c * P
                else:
                    for o in OFFS:
                        yield c * P + o
    elif name in ("n!", "n!+2j"):
        f = 1
        for n in range(2, 80):
            f *= n
            if name == "n!":
                yield f
            else:
                for o in OFFS:
                    yield f + o
    elif name == "2q":
        _, d, cnt, seed = family
        rng = random.Random(seed)
        lo = 10**d // 2
        for _ in range(cnt):
            while True:
                q = rng.randrange(lo, 2 * lo) | 1
                if is_prp(q):
                    break
            yield 2 * q
    elif name == "0 mod 30030":
        _, d, cnt, seed = family
        rng = random.Random(seed)
        lo = 10**d // 30030
        for _ in range(cnt):
            yield 30030 * rng.randrange(lo, 2 * lo)
    elif name == "2u,(u,15015)=1":
        _, d, cnt, seed = family
        rng = random.Random(seed)
        lo = 10**d // 2
        for _ in range(cnt):
            while True:
                u = rng.randrange(lo, 2 * lo)
                if math.gcd(u, 15015) == 1:
                    break
            yield 2 * u
    elif name == "random":
        _, d, cnt, seed = family
        rng = random.Random(seed)
        lo = 10**d // 2
        for _ in range(cnt):
            yield 2 * rng.randrange(lo, 2 * lo)


_SH = None


def work(family):
    global _SH
    if _SH is None:
        _SH = Shield(30000)
    sh = _SH
    n = 0
    sU = 0.0
    best_w = (0, 0, 0)
    best_r = (0.0, 0, 0)
    best_U = (0.0, 0, 0)
    tails = [0, 0, 0]
    over = 0
    for N in gen(family):
        if not (GAP_LO <= N < E222) or N % 2:
            continue
        w, t, idx = sh.w(N)
        if w is None:
            over += 1
            continue
        n += 1
        lnN = log(N)
        U = -t * log(1 - sh.mert / lnN)
        sU += U
        if w > best_w[0]:
            best_w = (w, N, t)
        if w / lnN**2 > best_r[0]:
            best_r = (w / lnN**2, N, w)
        if U > best_U[0]:
            best_U = (U, N, w)
        for i, u in enumerate((5, 8, 10)):
            if U >= u:
                tails[i] += 1
    return family, n, sU, best_w, best_r, best_U, tails, over


def main():
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    fams = [("2^k",), ("2^k+2j",), ("10^d",), ("10^d+2j",), ("c*P#",), ("c*P#+2j",), ("n!",), ("n!+2j",)]
    for d in (19, 30, 50, 80, 96):
        cnt = 20000 if d <= 50 else 10000
        fams += [("random", d, cnt, 7), ("2q", d, cnt, 11), ("0 mod 30030", d, cnt, 13), ("2u,(u,15015)=1", d, cnt, 17)]
    fams.sort(key=lambda f: -(f[1] * f[2]) if len(f) > 1 else 0)
    t0 = time.time()
    rows = []
    with Pool(procs) as pool:
        for r in pool.imap_unordered(work, fams):
            rows.append(r)
    rows.sort(key=lambda r: (len(r[0]) > 1, r[0][1:2], r[0][0]))
    lines = ["# family | count | mean U (model: 1) | max w  [N] | max w/ln^2 N [N, w] | max U [N, w] | ln(count) | #U>=5 (exp) | #U>=8 (exp) | #U>=10 (exp) | overflow"]
    js = []
    for fam, n, sU, bw, br, bU, tails, over in rows:
        if n == 0:
            continue
        nm = fam[0] + (f" d={fam[1]}" if len(fam) > 1 else "")
        def sh_(N):
            s = str(N)
            return s if len(s) <= 24 else f"{s[:8]}..{s[-6:]}({len(s)}d)"
        lines.append(f"{nm} | {n} | {sU/n:.3f} | {bw[0]} [{sh_(bw[1])}] | {br[0]:.4f} [{sh_(br[1])}, w={br[2]}] | {bU[0]:.2f} [{sh_(bU[1])}, w={bU[2]}] | {log(n):.2f} | "
                     f"{tails[0]} ({n*math.exp(-5):.1f}) | {tails[1]} ({n*math.exp(-8):.2f}) | {tails[2]} ({n*math.exp(-10):.3f}) | {over}")
        js.append(dict(family=nm, count=n, meanU=sU / n, max_w=bw[0], max_w_N=str(bw[1]), max_ratio=br[0], max_ratio_N=str(br[1]), max_ratio_w=br[2],
                       maxU=bU[0], maxU_N=str(bU[1]), maxU_w=bU[2], tails=tails, overflow=over))
    lines.append(f"# wall {time.time()-t0:.1f}s procs {procs}")
    open("structured_table.txt", "w", encoding="utf-8").write("\n".join(lines) + "\n")
    json.dump(js, open("structured_results.json", "w"), indent=1)
    print("\n".join(lines))


if __name__ == "__main__":
    main()
