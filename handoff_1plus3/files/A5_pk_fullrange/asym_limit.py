# -*- coding: utf-8 -*-
"""asym_limit.py -- heuristic exploration (NOT part of the proof) of the L -> infinity limit problem:
maximise bracket = 1 - loss_top - sum loss_i  subject to exponent E <= 1/2 - delta."""
import math, random, sys

def model(k, u, v, cs, a0=1, nblk=12):
    lam = k + 1 - u
    if lam <= 0 or v <= u: return -9, 9
    loss = (math.log(v / u) - 1 + u / v) / lam
    E = 0.0
    scale = 1.0
    a = a0
    for i in range(nblk):
        c = cs[min(i, len(cs) - 1)]
        Lg = math.log(c)
        J = 2 * a + 1
        eJ = Lg ** J / math.factorial(J)
        V = math.exp(-Lg)
        Vp = V
        if a == 0:
            Vp = 1.0
        elif Lg ** (2 * a) / math.factorial(2 * a) <= V:
            Vp = max(V, sum((-Lg) ** j / math.factorial(j) for j in range(2 * a + 1)))
        loss += eJ / Vp
        E += 2 * a * scale
        scale /= c
        a += 1
    return 1 - loss, 1 / u + E / v

def opt(k, delta, a0=1, iters=200000, seed=1):
    rng = random.Random(seed)
    best = None
    cur = dict(u=3.5, v=25.0, cs=[2.3, 2.9, 4.0, 4.0, 4.0])
    def val(p):
        b, E = model(k, p["u"], p["v"], p["cs"], a0)
        pen = max(0.0, E - (0.5 - delta))
        return b - 50 * pen, b, E
    cv = val(cur)
    for it in range(iters):
        q = dict(u=cur["u"], v=cur["v"], cs=list(cur["cs"]))
        r = rng.random()
        s = 0.05 if it < iters // 2 else 0.01
        if r < 0.3: q["u"] = min(k + 0.99, max(2.01, q["u"] * math.exp(rng.gauss(0, s))))
        elif r < 0.6: q["v"] = q["v"] * math.exp(rng.gauss(0, s))
        else:
            j = rng.randrange(len(q["cs"])); q["cs"][j] = max(1.01, q["cs"][j] * math.exp(rng.gauss(0, s)))
        qv = val(q)
        if qv[0] > cv[0]:
            cur, cv = q, qv
    return cur, cv

if __name__ == "__main__":
    for k in (3, 4, 5):
        for delta in (0.0, 0.005, 0.01, 0.02):
            for a0 in (1,):
                p, v = opt(k, delta, a0)
                print("k=%d delta=%.3f a0=%d: bracket=%.5f E=%.5f  u=%.4f v=%.3f cs=%s" % (k, delta, a0, v[1], v[2], p["u"], p["v"], [round(c, 3) for c in p["cs"]]))
