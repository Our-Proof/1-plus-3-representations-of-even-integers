"""A8 task 4(a): w(N) for random even N in [10^d, 2*10^d), d in {19,25,30,40,50,60,80,96}.

w(N) = least m in P2 (m>=2) with N-m prime.  Primality inside the search = Fermat base 2 +
strong test to the first 13 prime bases (deterministic below 3.3e24, probabilistic above);
every anchor declared "dead" is PROVEN composite (small divisor or failed Fermat/strong test),
so the reported w(N) is always a rigorous LOWER bound and an upper bound up to the primality of N-w.

Usage:  python wrand.py [scale] [procs]      (scale multiplies the sample sizes; default 1, procs default 6)
Output: wrand_results.json, wrand_table.txt
"""
import json, math, random, sys, time
from collections import Counter
from multiprocessing import Pool
from common import Shield

SIZES = {19: 2000000, 25: 1000000, 30: 1000000, 40: 500000, 50: 500000, 60: 300000, 80: 200000, 96: 200000}
CHUNKS = 12


def work(args):
    d, n, seed = args
    lnN = d * math.log(10) + math.log(1.5)
    M = int(0.5 * lnN * lnN) + 2000
    sh = Shield(M)
    rng = random.Random(seed)
    lo = 10**d // 2
    hw, ht = Counter(), Counter()
    top = []
    sw = st = srank = 0
    over = 0
    for _ in range(n):
        N = 2 * rng.randrange(lo, 2 * lo)
        w, t, idx = sh.w(N)
        if w is None:
            over += 1
            continue
        hw[w] += 1
        ht[t] += 1
        sw += w
        st += t
        srank += idx + 1
        if len(top) < 5 or w > top[-1][0]:
            top.append((w, t, idx + 1, N))
            top.sort(reverse=True)
            del top[5:]
    return d, n, M, sh.n, sh.mert, dict(hw), dict(ht), top, sw, st, srank, over


def main():
    scale = float(sys.argv[1]) if len(sys.argv) > 1 else 1.0
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    tasks = []
    for d, n in SIZES.items():
        n = max(CHUNKS, int(n * scale))
        for c in range(CHUNKS):
            tasks.append((d, n // CHUNKS, 1000 * d + c))
    tasks.sort(key=lambda a: -a[0])
    t0 = time.time()
    agg = {}
    with Pool(procs) as pool:
        for d, n, M, nanc, mert, hw, ht, top, sw, st, srank, over in pool.imap_unordered(work, tasks):
            a = agg.setdefault(d, dict(n=0, M=M, nanc=nanc, mert=mert, hw=Counter(), ht=Counter(), top=[], sw=0, st=0, srank=0, over=0))
            a["n"] += n
            a["hw"].update(hw)
            a["ht"].update(ht)
            a["top"] = sorted(a["top"] + top, reverse=True)[:8]
            a["sw"] += sw
            a["st"] += st
            a["srank"] += srank
            a["over"] += over
    out = {}
    lines = ["# d  samples  lnN  mean_w  median  q99  q99.9  max_w  max_w/lnN^2  mean_rank*2/lnN  mean_t  pred_mean_t  max_t  maxU  ln(samples)  tail(U>=5) e^-5  tail(U>=8) e^-8  overflow"]
    for d in sorted(agg):
        a = agg[d]
        n = a["n"] - a["over"]
        lnN = d * math.log(10) + math.log(1.5)
        ws = sorted(a["hw"].items())
        def q(f):
            c = 0
            for w, k in ws:
                c += k
                if c >= f * n:
                    return w
        rho = a["mert"] / lnN
        lam = -math.log(1 - rho)
        maxt = max(a["ht"])
        tail5 = sum(k for t, k in a["ht"].items() if t * lam >= 5) / n
        tail8 = sum(k for t, k in a["ht"].items() if t * lam >= 8) / n
        maxw = ws[-1][0]
        lines.append(
            f"{d} {n} {lnN:.2f} {a['sw']/n:.2f} {q(0.5)} {q(0.99)} {q(0.999)} {maxw} {maxw/lnN**2:.4f} {a['srank']/n*2/lnN:.4f} "
            f"{a['st']/n:.3f} {(1-rho)/rho:.3f} {maxt} {maxt*lam:.2f} {math.log(n):.2f} {tail5:.3e} {math.exp(-5):.3e} {tail8:.3e} {math.exp(-8):.3e} {a['over']}"
        )
        out[d] = dict(samples=n, lnN=lnN, M=a["M"], anchors=a["nanc"], mert=a["mert"], rho=rho, mean_w=a["sw"] / n, max_w=maxw,
                      mean_t=a["st"] / n, max_t=maxt, maxU=maxt * lam, overflow=a["over"],
                      top=[dict(w=w, t=t, rank=r, N=str(N)) for w, t, r, N in a["top"]],
                      hist_w=sorted(a["hw"].items()), hist_t=sorted(a["ht"].items()))
    lines.append(f"# wall {time.time()-t0:.1f}s, procs {procs}, scale {scale}")
    open("wrand_table.txt", "w").write("\n".join(lines) + "\n")
    json.dump(out, open("wrand_results.json", "w"))
    print("\n".join(lines))


if __name__ == "__main__":
    main()
