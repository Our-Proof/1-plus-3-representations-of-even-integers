# -*- coding: utf-8 -*-
"""V1 red team: independent re-derivation / re-evaluation of the tail inequality (T) of A5's THEOREM.md, section 7.
Does NOT import A5's code.  Own prime sieve, own formulas written from the text (T1)-(T10).

Part 1: evaluate eta_bar, C_V, RHS at L3 = 1e5 exactly as the theorem states; compare with A5's tail_k4.log.
Part 2: "honest" evaluation at many L >= L3 with the L-specific quantities (actual m(L), actual eps_i(L), tau_i(L),
        actual J_F = 2(m+3)+1) to test the uniformity claims:  eta(L) <= eta_bar,  RHS(L) decreasing,  (T) true,
        all side conditions (cond of Lemma 3 for blocks 1,2; log modulus <= L; N/L^2 >= 3 ...).
Part 3: stress the bounding formulas of (T2)/(T3) against EXACT block data inside the prime table (primes < 1e7):
        for blocks [e^{b/c}, e^{b}) with e^{b} <= 1e7 compare exact Lambda, s2, e_{2a+1}, V, V^+_{2a} and the exact
        loss e_{2a+1}(B)/V^+_{2a}(B) with the analytic bounds used in the tail (RS Theorem 5 form (2.1)).
usage: python tail_indep.py [k]
"""
import math, sys

def odd_primes_below(n):
    s = bytearray([1]) * n; s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(range(i * i, n, i)))
    return [i for i in range(3, n) if s[i]]

W = 10 ** 7
LOGW = math.log(W)

def main():
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    PR = odd_primes_below(W)
    g_tab = math.fsum(1.0 / (q - 1) for q in PR)
    lv_tab = math.fsum(-math.log1p(-1.0 / (q - 1)) for q in PR)
    print("odd primes < 1e7: %d   g_tab = %.12f   lv_tab = %.12f" % (len(PR), g_tab, lv_tab))
    u, v = 3.5, 25.0
    c1, c2, c3 = 2.3, 2.9, 3.8
    theta = 5.66
    lam = k + 1 - u
    L3 = 1.0e5
    cs = lambda i: c1 if i == 1 else (c2 if i == 2 else c3)
    fact = math.factorial

    def betas(L):
        z = L / v
        b = [z]
        i = 1
        while True:
            nb = b[-1] / cs(i)
            if nb < theta: break
            b.append(nb); i += 1
        return b                      # b[0..m], m = len(b)-1

    def block_loss(a, lo_b, hi_b, refine):
        """upper bound for e_{2a+1}(B)/Vlb, B = primes in [e^lo_b, e^hi_b), lo_b >= theta"""
        core = math.log(hi_b / lo_b)
        eps = 0.5 / lo_b ** 2 + 0.5 / hi_b ** 2
        tau = 1.0 / (math.exp(min(lo_b, 700)) - 2.0)
        Lup = core + eps + tau; Llo = core - eps; s2 = tau
        V = math.exp(-(Lup + s2))
        J = 2 * a + 1
        eJ = Lup ** J / fact(J)
        Vlb = V
        cond = Lup ** (2 * a) / fact(2 * a) <= V
        if refine and cond:
            vp = 1.0
            for j in range(1, 2 * a + 1):
                if j % 2: vp -= Lup ** j / fact(j)
                else: vp += max(0.0, Llo ** j / fact(j) - s2 * Lup ** (j - 2) / (2.0 * fact(j - 2)))
            Vlb = max(V, vp)
        return eJ / Vlb, cond, Lup, Llo, s2

    # ---------------- Part 1: the theorem's uniform constants at L3 ----------------
    z3 = L3 / v
    I = math.log(v / u) - 1 + u / v
    eps_top = (1 - u / v) / z3 ** 2 + 3.0 / (math.exp(min(z3, 700)) - 1)
    loss_top = (I + eps_top) / lam
    b = [z3, z3 / c1, z3 / (c1 * c2)]
    l1, cond1, *_ = block_loss(1, b[1], b[0], True)
    l2, cond2, *_ = block_loss(2, b[2], b[1], True)
    etiny = 1.0 / (math.exp(theta) - 2)
    Lbar = math.log(c3) + 0.5 / theta ** 2 * (1 + 1 / c3 ** 2) + etiny
    t = lambda i: Lbar ** (2 * i + 1) / fact(2 * i + 1) * math.exp(Lbar + etiny)
    S3 = t(3) + t(4) + t(5) / (1 - Lbar ** 2 / 156.0)
    S3_direct = sum(t(i) for i in range(3, 60))
    bF = c3 * theta
    an = math.log(bF / LOGW) + 0.5 / LOGW ** 2 + 0.5 / bF ** 2 + 1.0 / (W - 2)
    LF = g_tab + an
    lVF = lv_tab + an + 1.0 / (W - 2)
    lossF = LF ** 17 / fact(17) * math.exp(lVF)
    eta_bar = loss_top + l1 + l2 + S3 + lossF
    kappa = 0.5 / LOGW ** 2 + 0.5 / z3 ** 2 + 2.0 / (W - 2)
    CV = LOGW * math.exp(-lv_tab - kappa)
    rho = 2.0 + 4.0 / c1; Pi = c1 * c2
    for i in range(3, 400):
        rho += 2.0 * i / Pi; Pi *= c3
    dE = 0.5 - 1.0 / u - rho / v
    print("Part 1 (k=%d): loss_top=%.8f loss1=%.8f (cond %s) loss2=%.8f (cond %s) S3=%.8f (direct sum %.8f) lossF=%.3e"
          % (k, loss_top, l1, cond1, l2, cond2, S3, S3_direct, lossF))
    print("   eta_bar=%.8f  1-eta_bar=%.8f  CV=%.8f  rho=%.8f  deltaE=%.8f  Lbar=%.8f LF=%.6f lVF=%.6f"
          % (eta_bar, 1 - eta_bar, CV, rho, dE, Lbar, LF, lVF))

    def mbar(L): return 2.0 + math.log(L / v / (theta * c1 * c2)) / math.log(c3)
    def logRHS(L):                       # log of right side of (T), with the theorem's uniform bounds
        z = L / v
        r1 = math.log(0.2 * L + 4) + math.log(2 + 1 / lam) - dE * L + 2 * (mbar(L) + 3) * c3 * theta
        r2 = math.log(L / math.log(2) + 1) - L
        r3 = -math.log(lam) + math.log(z / LOGW) + g_tab + kappa - z      # ~ B (using e^z - 1 ~ e^z; add 1e-6)
        mx = max(r1, r2, r3 + 1e-6)
        return 2 * math.log(L) + mx + math.log(sum(math.exp(r - mx) for r in (r1, r2, r3 + 1e-6)))
    lhs = math.log(CV * v * (1 - eta_bar))
    print("   log LHS(T) = %.6f   log RHS(T) at L3 = %.4f" % (lhs, logRHS(L3)))

    # ---------------- Part 2: honest evaluation on a grid of L >= L3 ----------------
    print("Part 2: L, m(L), eta(L) [L-specific], eta_bar - eta(L), logRHS(L), max log-modulus / L")
    worst = -1.0; prevR = None; ok2 = True
    grid = [L3 * (1 + 0.001 * j) for j in range(0, 3000)] + [L3 * 10 ** (0.01 * j) for j in range(60, 2600)]
    grid.sort()
    shown = 0
    for L in grid:
        bb = betas(L); m = len(bb) - 1; z = L / v
        if m < 5: ok2 = False; print("  m<5 at", L)
        if not (theta <= bb[m] < c3 * theta): ok2 = False; print("  beta_m out of range", L, bb[m])
        if m > mbar(L) + 1e-12: ok2 = False; print("  m > mbar", L)
        eta = (I + (1 - u / v) / z ** 2 + 3.0 / (math.exp(min(z, 700)) - 1)) / lam
        for i in range(1, m + 1):
            li, cond, *_ = block_loss(i, bb[i], bb[i - 1], refine=(i <= 2))
            if i <= 2 and not cond: ok2 = False; print("  Lemma-3 condition fails", L, i)
            eta += li
        JF = 2 * (m + 3) + 1
        # final block: primes < e^{beta_m}; use table part + analytic part if beta_m > log W
        if bb[m] > LOGW:
            anF = math.log(bb[m] / LOGW) + 0.5 / LOGW ** 2 + 0.5 / bb[m] ** 2 + 1.0 / (W - 2)
            LFm = g_tab + anF; lVFm = lv_tab + anF + 1.0 / (W - 2)
        else:
            LFm = g_tab; lVFm = lv_tab          # crude (full table) upper bound
        if not JF > LFm: ok2 = False
        eta += LFm ** JF / fact(JF) * math.exp(lVFm)
        if eta > eta_bar + 1e-15: ok2 = False; print("  eta(L) > eta_bar at L=%r: %r > %r" % (L, eta, eta_bar))
        worst = max(worst, eta)
        # modulus size and RHS monotonicity
        logmod = L / u + sum(2 * i * bb[i - 1] for i in range(1, m + 1)) + z + (2 * (m + 3)) * bb[m]
        logT0 = sum(2 * i * bb[i - 1] for i in range(1, m + 1)) + 2 * (m + 3) * bb[m]
        if logmod > L: ok2 = False; print("  modulus > N at", L)
        # log T0 <= rho*z + 2(mbar+3) c3 theta.  Compare via the exact difference (floats cannot resolve it for huge L):
        #   rho*z - sum_{i<=m} 2 i beta_{i-1} = sum_{i>m} 2 i z / Pi_{i-1} = beta_m * sum_{j>=1} 2(m+j)/c3^{j-1}  (m >= 2)
        tails = bb[m] * sum(2.0 * (m + j) / c3 ** (j - 1) for j in range(1, 200))
        if 2 * (m + 3) * bb[m] - tails > 2 * (mbar(L) + 3) * c3 * theta: ok2 = False; print("  T0 bound fails", L)
        if L < 1e12 and logT0 > rho * z + 2 * (mbar(L) + 3) * c3 * theta + 1e-6: ok2 = False; print("  T0 bound fails (direct)", L)
        R = logRHS(L)
        if prevR is not None and R > prevR + 1e-9: ok2 = False; print("  RHS not decreasing at", L)
        prevR = R
        if not lhs > R: ok2 = False; print("  (T) fails at", L)
        if shown < 6 or L > 1e30 and shown < 9:
            print("  L=%.6g m=%d eta=%.8f gap=%.3e logRHS=%.2f logmod/L=%.4f" % (L, m, eta, eta_bar - eta, R, logmod / L)); shown += 1
    print("   max eta(L) on grid = %.8f (eta_bar = %.8f);  Part 2 %s" % (worst, eta_bar, "OK" if ok2 else "PROBLEM"))

    # ---------------- Part 3: analytic bounds vs exact data inside the table ----------------
    print("Part 3: exact vs analytic for blocks [e^{b/c}, e^b) inside the table")
    import bisect
    ok3 = True
    def exact_block(lo, hi, a):
        i0 = bisect.bisect_left(PR, lo); i1 = bisect.bisect_left(PR, hi)
        J = 2 * a + 1
        e = [0.0] * (J + 1); e[0] = 1.0
        Lam = 0.0; s2 = 0.0; lV = 0.0
        for q in PR[i0:i1]:
            g = 1.0 / (q - 1)
            Lam += g; s2 += g * g; lV += -math.log1p(-g)
            for j in range(J, 0, -1): e[j] += e[j - 1] * g
        Vp = sum((-1) ** j * e[j] for j in range(2 * a + 1))
        return Lam, s2, math.exp(-lV), e, Vp, i1 - i0
    for (bhi, c, a) in [(16.0, 2.3, 1), (16.0, 2.9, 2), (16.0, 2.8, 3), (15.0, 2.3, 1), (15.0, 2.6, 2), (13.0, 2.2, 1),
                        (16.1, 1.5, 1), (16.1, 1.2, 1), (14.0, 2.4, 2), (12.0, 2.1, 1), (16.0, 3.8 / 1.4, 3)]:
        blo = bhi / c
        if blo < theta: continue
        Lam, s2, V, e, Vp, n = exact_block(math.exp(blo), math.exp(bhi), a)
        bound, cond, Lup, Llo, s2b = block_loss(a, blo, bhi, True)
        exact_loss = e[2 * a + 1] / Vp
        good = (Llo <= Lam <= Lup) and (s2 <= s2b) and (exact_loss <= bound) and (V >= math.exp(-(Lup + s2b)))
        ok3 &= good
        print("  b=[%.3f,%.3f) a=%d n=%d: Lam=%.6f in [%.6f, %.6f]  s2=%.2e<=%.2e  e_{2a}=%.5f V=%.5f (cond exact %s / bound %s)"
              "  exact loss=%.6f <= bound %.6f  %s" % (blo, bhi, a, n, Lam, Llo, Lup, s2, s2b, e[2 * a], V, e[2 * a] <= V, cond,
                                                       exact_loss, bound, "ok" if good else "FAIL"))
    print("   Part 3", "OK" if ok3 else "PROBLEM")

if __name__ == "__main__":
    main()
