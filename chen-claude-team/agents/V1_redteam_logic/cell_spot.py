# -*- coding: utf-8 -*-
"""V1 red team: independent spot check of inequality (I) for certificate cells whose data lie entirely inside the
prime table (y < 1e7 and few primes below z1), by BRUTE-FORCE ENUMERATION straight from the definitions of
THEOREM.md sections 4-6 (no use of A5's wsieve.py, no T0/W0 product formulas):

  * D_0^*, D_i^* are enumerated explicitly as lists of (d, mu(d), ell(d), phi(d));
  * every GRH modulus m = d (d in D^*), q d and q^2 d (q <= Q2), d in D_0^*, contributes |coef| * (c0 + c1*ell(m))
    with the EXACT ell(m) = log m - sum_{p|m} log p/(p-1);
  * eta is computed with the exact worst case over ALL subsets S_i of B_i (exhaustive over subsets!), i.e.
        eta_true := max over (S_i) of [ sum_i e_{2a_i+1}(S_i)/V^+_{2a_i}(S_i) ] + A1/lam
        Vlb_true := min over (S_i) of prod_i V^+_{2a_i}(S_i)
    so this checks the uniformisation in N independently of Lemma 3;
  * Triv and B from the definition.
Then (I) is evaluated and compared with the margin/bracket stored in cells_k<k>.json (A5's numbers).
A5's bound must be on the safe side:  A5 bracket <= 1 - eta_true (up to rounding), A5 margin <= our margin.
usage: python cell_spot.py [k] [cell indices ...]
"""
import sys, json, math, itertools, bisect

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]

W = 10 ** 7
P = [p for p in primes_upto(W) if p >= 3]

def spot(k, c):
    La, Lb, ly, Q2 = c["La"], c["Lb"], c["ly"], c["Q2"]
    blocks = c["blocks"]
    if ly >= math.log(W): return None
    y = math.exp(ly); lam = k + 1 - Lb / ly
    z1 = math.exp(blocks[0][0])
    Bs = []
    for lhi, llo, a in blocks:
        hi, lo = math.exp(lhi), math.exp(llo)
        Bs.append(([q for q in P[:200] if lo * (1 - 1e-12) <= q < hi], a))
    low = [q for q in P[:200] if q < z1]
    assert sorted(q for b, a in Bs for q in b) == low, "blocks do not partition odd primes < z1"
    if sum(len(b) for b, a in Bs) > 16: return None
    Q0 = [q for q in P if z1 <= q < y]
    w = [1 - math.log(q) / ly for q in Q0]
    # --- worst case over subsets (uniformisation in N) ---
    def esym(gs, J):
        e = [0.0] * (J + 1); e[0] = 1.0
        for g in gs:
            for j in range(J, 0, -1): e[j] += e[j - 1] * g
        return e
    loss_max = []; Vp_min = []
    for b, a in Bs:
        lm = 0.0; vm = 1e9
        for r in range(len(b) + 1):
            for sub in itertools.combinations(b, r):
                e = esym([1.0 / (q - 1) for q in sub], 2 * a + 1)
                vp = sum((-1) ** j * e[j] for j in range(2 * a + 1))
                assert vp > 0
                lm = max(lm, e[2 * a + 1] / vp); vm = min(vm, vp)
        loss_max.append(lm); Vp_min.append(vm)
    A1 = math.fsum(wq * q / (q - 1.0) ** 2 for q, wq in zip(Q0, w))
    eta_true = A1 / lam + sum(loss_max)          # (upper bound of the true worst case: maxima taken blockwise)
    Vlb_true = 1.0
    for v in Vp_min: Vlb_true *= v
    # --- explicit moduli ---
    def ell_sqfree(prs): return sum(math.log(q) * (q - 2) / (q - 1) for q in prs)
    def blockdivs(b, lo, hi):
        return [cmb for j in range(lo, hi + 1) for cmb in itertools.combinations(b, j)]
    D0 = [()]
    for b, a in Bs:
        D0 = [d + e for d in D0 for e in blockdivs(b, 0, 2 * a)]
    Dstar = list(D0)
    for i, (b, a) in enumerate(Bs):
        cur = [()]
        for j, (b2, a2) in enumerate(Bs):
            cur = [d + e for d in cur for e in (blockdivs(b2, 2 * a2 + 1, 2 * a2 + 1) if j == i else blockdivs(b2, 0, 2 * a2))]
        Dstar += cur
    T0 = len(D0); ellD0 = [ell_sqfree(d) for d in D0]
    sum_ell_D = sum(ell_sqfree(d) for d in Dstar)
    c0 = La / (8 * math.pi) + 1 / (4 * math.pi) + 6.0 / La
    c1 = 1 / (2 * math.pi) + 3.0 / La
    R = c0 * len(Dstar) + c1 * sum_ell_D
    W0 = sum(ellD0)
    # weighted moduli q^j d, (q,j) in G:  ell(q^j d) = j log q - log q/(q-1) + ell(d)   (exact)
    Rw = 0.0
    for q, wq in zip(Q0, w):
        lq = math.log(q)
        js = [1, 2] if q <= Q2 else [1]
        for j in js:
            Rw += wq * (c0 * T0 + c1 * ((j * lq - lq / (q - 1)) * T0 + W0))
    R += Rw / lam
    # Triv and B
    triv = 0.0
    for q, wq in zip(Q0, w):
        triv += wq / (q * q * (q - 1.0)) if q <= Q2 else wq / (q * (q - 1.0))
    sumD0inv = 0.0
    for d in D0:
        v = 1.0
        for q in d: v /= q
        sumD0inv += v                                   # exact sum_{d in D0*} 1/d  (<= exp(sum 1/q))
    Btriv = triv * sumD0inv / lam
    Btriv_thm = triv * math.exp(sum(1.0 / q for q in low)) / lam
    LiN = 1 / Lb + 1 / Lb ** 2 - 3 * math.exp(-La)
    LHS = Vlb_true * (1 - eta_true) * LiN - Btriv_thm
    RHS = R * math.exp(-La / 2) + (La / math.log(2) + 1) * math.exp(-La)
    return dict(lam=lam, nQ=len(Q0), nD=len(Dstar), T0=T0, eta=eta_true, bracket=1 - eta_true, Vlb=Vlb_true,
                margin=math.log(LHS) - math.log(RHS) if LHS > 0 else float("-inf"), B=Btriv_thm, Bexact=Btriv,
                main=Vlb_true * (1 - eta_true) * LiN, RHS=RHS)

def main():
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    cells = json.load(open(r"E:/code/chen/chen-claude-team/agents/A5_pk_fullrange/cells_k%d.json" % k))
    idxs = [int(a) for a in sys.argv[2:]] or list(range(0, 60))
    worst = 1e9; n = 0; bad = 0
    for i in idxs:
        c = cells[i]
        r = spot(k, c)
        if r is None: continue
        n += 1
        d_m = r["margin"] - c["margin"]; d_b = r["bracket"] - c["bracket"]
        flag = "" if (d_m >= -1e-6 and d_b >= -1e-7) else "  <-- A5 NOT on the safe side"
        if flag: bad += 1
        worst = min(worst, r["margin"])
        if i < 6 or i % 10 == 0 or flag:
            print("cell %3d La=%.4f lam=%.4f |Q0|=%d |D*|=%d: bracket ours %.6f / A5 %.6f ; margin ours %.4f / A5 %.4f ; B=%.3e main=%.3e%s"
                  % (i, c["La"], r["lam"], r["nQ"], r["nD"], r["bracket"], c["bracket"], r["margin"], c["margin"], r["B"], r["main"], flag))
    print("k=%d: cells brute-forced: %d; minimal margin (ours) %.4f; cells where A5 is not on the safe side: %d" % (k, n, worst, bad))

if __name__ == "__main__":
    main()
