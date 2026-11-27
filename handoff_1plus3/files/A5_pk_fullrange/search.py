# -*- coding: utf-8 -*-
"""search.py -- parameter search for cells (NOT part of the proof; verify.py re-checks every cell)."""
import math, random, json, sys
import wsieve as ws

L3 = math.log(3.0)

def make_blocks(Lb, p):
    """p = dict(v, a0, cs(list), lfin, afin)"""
    lz1 = Lb / p["v"]
    blocks = []
    lhi = lz1
    a = p["a0"]
    i = 0
    while True:
        if lhi <= p["lfin"]:
            if lhi > L3:
                blocks.append((lhi, L3, p["afin"]))
            break
        c = p["cs"][min(i, len(p["cs"]) - 1)]
        llo = lhi / c
        if llo <= L3 + 1e-12:
            blocks.append((lhi, L3, a))
            break
        if llo < p["lfin"]:
            llo = p["lfin"]
        blocks.append((lhi, llo, a))
        lhi = llo
        a += 1
        i += 1
        if i > 60:
            break
    return blocks

def score(k, La, Lb, p):
    try:
        blocks = make_blocks(Lb, p)
        if not blocks:
            return -1e9, None
        ly = Lb / p["u"]
        ok, LHS, RHS, info = ws.check_cell(k, La, Lb, ly, p["Q2"], blocks)
    except (ValueError, OverflowError, ZeroDivisionError) as e:
        return -1e9, None
    if "err" in info:
        return -1e9, None
    if info["bracket"] <= 0 or info["lLHS"] == -math.inf:
        # pseudo-score: push bracket up while keeping the remainder below the main-term scale
        exc = max(0.0, info["lR"] - (info["lmain"] - 4.0))
        return -1000.0 + 100.0 * min(0.0, info["bracket"]) - exc, None
    if MODE[0] == "bracket":
        # maximize bracket subject to exponent margin >= MODE[1] * La
        slack = (info["lLHS"] - info["lRHS"]) - MODE[1] * La
        return (info["bracket"] if slack >= 0 else -1.0 + slack / La), (ly, blocks)
    if MODE[0] == "balanced":
        # prefer a comfortable bracket once the remainder margin is large
        return min(info["lLHS"] - info["lRHS"], 30.0) + 200.0 * min(info["bracket"], 0.03), (ly, blocks)
    return info["lLHS"] - info["lRHS"], (ly, blocks)

MODE = ["ratio", 0.0]

def perturb(p, k, rng, scale=1.0):
    q = dict(p)
    q["cs"] = list(p["cs"])
    r = rng.random()
    if r < 0.25:
        q["u"] = min(k + 0.999, max(2.0, p["u"] * math.exp(rng.gauss(0, 0.03 * scale))))
    elif r < 0.5:
        q["v"] = max(q["u"] * 1.05, p["v"] * math.exp(rng.gauss(0, 0.06 * scale)))
    elif r < 0.75:
        j = rng.randrange(len(q["cs"]))
        q["cs"][j] = max(1.05, q["cs"][j] * math.exp(rng.gauss(0, 0.1 * scale)))
    elif r < 0.83:
        q["lfin"] = max(L3 + 0.01, p["lfin"] + rng.gauss(0, 0.3 * scale))
    elif r < 0.9:
        q["afin"] = max(0, p["afin"] + rng.choice([-1, 1]))
    elif r < 0.95:
        q["a0"] = max(0, min(3, p["a0"] + rng.choice([-1, 1])))
    else:
        q["Q2"] = max(3, int(p["Q2"] * math.exp(rng.gauss(0, 0.5))))
    return q

def optimize(k, La, Lb, seeds=4, iters=1500, init=None, rng=None):
    rng = rng or random.Random(12345)
    best = (-1e18, None, None)
    starts = []
    if init is not None:
        starts.append(init)
    for s in range(seeds):
        starts.append(dict(u=rng.uniform(2.3, min(k + 0.9, 4.5)), v=rng.uniform(8, 40), a0=1,
                           cs=[rng.uniform(1.5, 4), rng.uniform(1.5, 4), rng.uniform(1.5, 5)],
                           lfin=rng.uniform(L3 + 0.1, 4.5), afin=rng.randint(2, 8), Q2=rng.choice([100, 1000, 10000])))
    for p in starts:
        sc, cell = score(k, La, Lb, p)
        cur = (sc, p, cell)
        for it in range(iters):
            q = perturb(cur[1], k, rng, scale=1.0 if it < iters // 2 else 0.4)
            sc2, cell2 = score(k, La, Lb, q)
            if sc2 > cur[0]:
                cur = (sc2, q, cell2)
        if cur[0] > best[0]:
            best = cur
    return best

if __name__ == "__main__":
    ws.build_tables()
    k = int(sys.argv[1])
    init = None
    args = sys.argv[2:]
    if args[0].startswith("bracket"):
        MODE[0] = "bracket"; MODE[1] = float(args[0].split("=")[1]); args = args[1:]
    for La in [float(x) for x in args]:
        Lb = La + (0.05 if La < 60 else 0.002 * La)
        sc, p, cell = optimize(k, La, Lb, init=init, seeds=3, iters=2500)
        init = p
        print("k=%d La=%.3f Lb=%.3f  log(LHS/RHS)=%.4f" % (k, La, Lb, sc))
        if p:
            print("   u=%.3f v=%.3f a0=%d cs=%s lfin=%.3f afin=%d Q2=%d" % (p["u"], p["v"], p["a0"], [round(c,3) for c in p["cs"]], p["lfin"], p["afin"], p["Q2"]))
            bl = make_blocks(Lb, p)
            ok, LHS, RHS, info = ws.check_cell(k, La, Lb, Lb / p["u"], p["Q2"], bl)
            print("   eta=%.4f lam=%.3f lR=%.2f lmain=%.2f  blocks(log):" % (info.get("eta", -1), info.get("lam", -1), info.get("lR", 0), info.get("lmain", 0)), [(round(b[0], 2), round(b[1], 2), b[2]) for b in bl][:9])
        sys.stdout.flush()
