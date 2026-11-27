# -*- coding: utf-8 -*-
"""V1 red team: second implementation of inequality (I) for ALL certificate cells, written from the TEXT of
THEOREM.md section 6, items (B1)-(B8) (not from wsieve.py).  Purpose: check that text and code agree (task item 10),
in particular the interface "tabulated primes < 1e7 / analytic bounds beyond", and re-derive bracket = 1 - eta and
the margin log(LHS/RHS) of every cell.  Double precision, no outward rounding (so agreement with A5 is expected
up to ~1e-6; A5's numbers must not be noticeably MORE optimistic than ours).

Deliberate differences from A5 (ours are sharper but still valid bounds, see comments):
  - sum_{q in block} 1/q in the analytic range is bounded by core+err (A5 uses the bound for sum 1/(q-1)).
usage: python cells_indep.py [k]
"""
import sys, json, math, bisect

W = 10 ** 7
LOGW = math.log(W)

def odd_primes_below(n):
    s = bytearray([1]) * n; s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(range(i * i, n, i)))
    return [i for i in range(3, n) if s[i]]

PR = odd_primes_below(W)
NP = len(PR)

def prefix(f):
    acc = [0.0] * (NP + 1); s = 0.0; c = 0.0
    for i, q in enumerate(PR):
        yv = f(q) - c; t = s + yv; c = (t - s) - yv; s = t      # Kahan
        acc[i + 1] = s
    return acc

print("building prefix tables ...", flush=True)
T_g = prefix(lambda q: 1.0 / (q - 1))
T_g2 = prefix(lambda q: 1.0 / ((q - 1) * (q - 1.0)))
T_lv = prefix(lambda q: -math.log1p(-1.0 / (q - 1)))
T_inv = prefix(lambda q: 1.0 / q)
T_ell = prefix(lambda q: math.log(q) * (q - 2) / (q - 1))
T_a = prefix(lambda q: q / ((q - 1.0) * (q - 1.0)))
T_al = prefix(lambda q: math.log(q) * q / ((q - 1.0) * (q - 1.0)))
T_lg = prefix(lambda q: math.log(q))
T_lg2 = prefix(lambda q: math.log(q) ** 2)
T_sq = prefix(lambda q: 1.0 / (q * (q - 1.0)))
T_sql = prefix(lambda q: math.log(q) / (q * (q - 1.0)))
T_cu = prefix(lambda q: 1.0 / (q * q * (q - 1.0)))

def rng(T, i0, i1): return T[i1] - T[i0] if i1 > i0 else 0.0
def lse(v):
    v = [x for x in v if x > -math.inf]
    if not v: return -math.inf
    m = max(v); return m + math.log(sum(math.exp(x - m) for x in v))
def lbinom(n, j):
    if j < 0 or j > n: return -math.inf
    return math.lgamma(n + 1) - math.lgamma(j + 1) - math.lgamma(n - j + 1)
def lpow_fact(lx, j): return j * lx - math.lgamma(j + 1)        # log(x^j / j!)
def expm(la): return math.exp(min(la, 700.0))

def block(lhi, llo, a):
    J = 2 * a + 1
    Lup = Llo = s2 = lV = sinv = ellsum = 0.0; n_tab = 0; i0 = i1 = 0
    if llo < LOGW:                       # (B1) table part: primes lo <= q < min(hi, W), boundaries widened by 1e-9
        i0 = bisect.bisect_left(PR, math.exp(llo) * (1 - 1e-9))
        i1 = bisect.bisect_left(PR, math.exp(lhi) * (1 + 1e-9)) if lhi < LOGW else NP
        n_tab = i1 - i0
        Lup += rng(T_g, i0, i1); Llo += rng(T_g, i0, i1); s2 += rng(T_g2, i0, i1); lV += rng(T_lv, i0, i1)
        sinv += rng(T_inv, i0, i1); ellsum = rng(T_ell, i0, i1)
    analytic = lhi > LOGW
    if analytic:                         # (B1),(B3) analytic part [max(lo,W), hi)
        la = max(llo, LOGW)
        core = math.log(lhi / la); err = 0.5 / la ** 2 + 0.5 / lhi ** 2; tiny = 1.0 / (expm(la) - 2.0)
        Lup += core + err + tiny; Llo += max(0.0, core - err); s2 += tiny; lV += core + err + tiny + tiny
        sinv += core + err
    V = math.exp(-lV)
    # (B2) e_{2a+1}(B) upper bound, (B4) Vlb
    if (not analytic) and n_tab <= 400:
        e = [0.0] * (J + 1); e[0] = 1.0
        for t in range(i0, i1):
            g = 1.0 / (PR[t] - 1)
            for j in range(min(J, t - i0 + 1), 0, -1): e[j] += e[j - 1] * g
        eJ = e[J]
        if a == 0: Vlb = 1.0
        else:
            Vlb = V
            if e[2 * a] <= V: Vlb = max(V, sum((-1) ** j * e[j] for j in range(2 * a + 1)))
    else:
        eJ = math.exp(lpow_fact(math.log(Lup), J))
        if a == 0: Vlb = 1.0
        else:
            Vlb = V
            if math.exp(lpow_fact(math.log(Lup), 2 * a)) <= V and Llo > 0:
                vp = 1.0
                for j in range(1, 2 * a + 1):
                    if j % 2: vp -= math.exp(lpow_fact(math.log(Lup), j))
                    else:
                        low = math.exp(lpow_fact(math.log(Llo), j)) - s2 * (math.exp(lpow_fact(math.log(Lup), j - 2)) if j > 2 else 1.0) / 2.0
                        vp += max(0.0, low)
                Vlb = max(V, vp)
    # (B5),(B6) counts and ell
    if not analytic:
        n = n_tab
        lcnt = lse([lbinom(n, j) for j in range(0, 2 * a + 1)])
        lodd = lbinom(n, J)
        lbar = ellsum * math.exp(lse([lbinom(n - 1, j - 1) for j in range(1, 2 * a + 1)]) - lcnt) if (a > 0 and n > 0) else 0.0
        lbar_odd = ellsum * J / n if n > 0 else 0.0
    else:
        ln_pi = lhi - math.log(lhi) + math.log1p(1.5 / lhi)          # log of RS-b bound for pi(hi) >= #B
        ln = ln_pi if n_tab == 0 else ln_pi                            # #B <= pi(hi) already (A5 adds n_tab: more generous)
        lcnt = lse([lpow_fact(ln, j) for j in range(0, 2 * a + 1)])
        lodd = lpow_fact(ln, J)
        lbar = 2 * a * lhi; lbar_odd = J * lhi
    return dict(loss=eJ / Vlb, lVlb=math.log(Vlb), lcnt=lcnt, lodd=lodd, lbar=lbar, lbar_odd=lbar_odd, sinv=sinv)

def top(lz1, ly, Q2):
    A1 = 0.0; lC = []; lWL = []; C2 = WL2 = triv = 0.0
    if lz1 < LOGW:
        i0 = bisect.bisect_left(PR, math.exp(lz1) * (1 - 1e-9))
        i1 = bisect.bisect_left(PR, math.exp(ly) * (1 + 1e-9)) if ly < LOGW else NP
        A1 += rng(T_a, i0, i1) - rng(T_al, i0, i1) / ly
        c1 = (i1 - i0) - rng(T_lg, i0, i1) / ly
        wl1 = rng(T_lg, i0, i1) - rng(T_lg2, i0, i1) / ly
        if c1 > 0: lC.append(math.log(c1))
        if wl1 > 0: lWL.append(math.log(wl1))
        # squares through GRH only for tabulated q <= Q2 (i.e. effective Q2 = min(Q2, W))
        i2 = max(i0, min(bisect.bisect_right(PR, Q2), i1))
        C2 = max(0.0, (i2 - i0) - rng(T_lg, i0, i2) / ly)
        WL2 = 2.0 * max(0.0, rng(T_lg, i0, i2) - rng(T_lg2, i0, i2) / ly)
        triv += rng(T_cu, i0, i2)                                             # j >= 3, q <= Q2 (w <= 1)
        triv += max(0.0, rng(T_sq, i2, i1) - rng(T_sql, i2, i1) / ly)         # j >= 2, Q2 < q < min(y, W)
        if ly > LOGW: triv += 1.0 / (W - 1.0)                                 # j >= 2, q >= W
    else:
        triv += 1.0 / (expm(lz1) - 1.0)
    if ly > LOGW:
        la = max(lz1, LOGW); wa = 1.0 - la / ly
        A1 += (math.log(ly / la) - 1.0 + la / ly) + wa / la ** 2 + 3.0 / (expm(la) - 1.0)
        lc = ly - math.log(ly) + lse([math.log(1 / ly + 2.5 / ly ** 2 + 40.0 / ly ** 3), -0.5 * ly - 3 * math.log(la) + math.log(5.0)])
        lC.append(lc); lWL.append(lc + math.log(ly))
    return dict(A1=A1, lC1=lse(lC), lWL1=lse(lWL), C2=C2, WL2=WL2, triv=triv)

def cell(k, c):
    La, Lb, ly, Q2 = c["La"], c["Lb"], c["ly"], c["Q2"]; blocks = c["blocks"]
    lam = k + 1 - Lb / ly
    assert lam > 0 and La <= Lb and La >= 42.8
    lz1 = blocks[0][0]; assert math.log(3) < lz1 < ly
    prev = lz1
    for lhi, llo, a in blocks:
        assert lhi == prev and llo < lhi and a >= 0 and int(a) == a; prev = llo
    assert prev <= math.log(3.0) + 1e-12
    td = top(lz1, ly, Q2)
    eta = td["A1"] / lam; lV = 0.0; lT0 = 0.0; sinv = 0.0; lbar_sum = 0.0; bds = []
    for lhi, llo, a in blocks:
        b = block(lhi, llo, a); bds.append(b)
        eta += b["loss"]; lV += b["lVlb"]; lT0 += b["lcnt"]; sinv += b["sinv"]; lbar_sum += b["lbar"]
    bracket = 1 - eta
    LiN = 1 / Lb + 1 / Lb ** 2 - 3 * math.exp(-La)
    B = td["triv"] * math.exp(sinv) / lam
    LHS = math.exp(lV) * bracket * LiN - B
    c0 = La / (8 * math.pi) + 1 / (4 * math.pi) + 6.0 / La; c1 = 1 / (2 * math.pi) + 3.0 / La
    terms = [lT0 + math.log(c0 + c1 * lbar_sum)]                                   # d in D_0^*
    for b in bds:                                                                  # d in D_i^*
        if b["lodd"] > -math.inf:
            terms.append(lT0 + b["lodd"] - b["lcnt"] + math.log(c0 + c1 * (lbar_sum + b["lbar_odd"])))
    lCtot = lse([td["lC1"], math.log(td["C2"]) if td["C2"] > 0 else -math.inf])
    lWtot = lse([td["lWL1"], math.log(td["WL2"]) if td["WL2"] > 0 else -math.inf])
    terms.append(lT0 + lCtot - math.log(lam) + math.log(c0 + c1 * lbar_sum))       # (1/lam)(C1+C2)(c0 T0 + c1 W0)
    terms.append(lT0 + lWtot - math.log(lam) + math.log(c1))                       # (1/lam) c1 (WL1+WL2) T0
    lR = lse(terms) - 0.5 * La
    lRHS = lse([lR, math.log(La / math.log(2.0) + 1.0) - La])
    return bracket, (math.log(LHS) - lRHS if LHS > 0 and bracket > 0 else -math.inf), B / (math.exp(lV) * bracket * LiN) if bracket > 0 else float("nan")

def main():
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    cells = json.load(open(r"E:/code/chen/chen-claude-team/agents/A5_pk_fullrange/cells_k%d.json" % k))
    minb = 1e9; minm = 1e9; maxdb = 0.0; maxdm = -1e9; mindm = 1e9; fails = 0; worstB = 0.0
    prev = None
    for i, c in enumerate(cells):
        br, mg, Bfrac = cell(k, c)
        if not (br > 0 and mg > 1e-3): fails += 1; print("cell %d FAILS in the independent evaluation: bracket %r margin %r" % (i, br, mg))
        if prev is not None and c["La"] > prev: fails += 1; print("gap before cell", i)
        prev = c["Lb"]
        minb = min(minb, br); minm = min(minm, mg); worstB = max(worstB, Bfrac)
        db = br - c["bracket"]; dm = mg - c["margin"]
        maxdb = max(maxdb, abs(db)); maxdm = max(maxdm, dm); mindm = min(mindm, dm)
        if i in (0, 37, 38, 100, 200, 255, 256, 300, 500, 779) or abs(db) > 1e-6 or dm < -1e-3:
            print("cell %3d La=%10.4f: bracket ours %.8f A5 %.8f (diff %+.2e); margin ours %.4f A5 %.4f (diff %+.4f); B/main=%.3f"
                  % (i, c["La"], br, c["bracket"], db, mg, c["margin"], dm, Bfrac))
    print("k=%d: cells %d, first La=%.4f (log 4e18 = %.8f), last Lb=%.4f" % (k, len(cells), cells[0]["La"], math.log(4e18), cells[-1]["Lb"]))
    print("   min bracket (ours) %.6f, min margin (ours) %.4f, max |bracket diff| %.2e, margin diff (ours - A5) in [%.4f, %.4f], max B/main %.3f"
          % (minb, minm, maxdb, mindm, maxdm, worstB))
    print("RESULT:", "ALL CELLS CONFIRMED" if fails == 0 else "%d PROBLEMS" % fails)

if __name__ == "__main__":
    main()
