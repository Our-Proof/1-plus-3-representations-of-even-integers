#!/usr/bin/env python3
"""
V2_redteam_numeric -- independent recomputation of the tail inequality (T), THEOREM.md section 7,
(T1)-(T10), k = 4, using the interval arithmetic of v2_verify.py.  Written from THEOREM.md only.

Also: (i) monotonicity of the three RHS terms on a grid of L in [1e5, 1e7];
      (ii) side conditions as m(L) changes;
      (iii) cross-check: the tail parameters at sample L are fed, as one-point "cells",
            to the cell verifier check_cell() (inequality (I)); eta(L) must be <= eta_bar.

usage: python v2_tail.py [K]      (K = 4 default; K = 5 uses lambda = 2.5)
"""
import sys, time, bisect
from decimal import Decimal as D
from math import factorial
from v2_verify import I, Table, sieve, check_cell, boundary_index, CN, LN2, LN3, LNW, W, PI, lnf

K = int(sys.argv[1]) if len(sys.argv) > 1 else 4      # tail.py of A5 uses the same u,v,c,theta for k = 4 and k = 5
U = D('3.5'); V = 25
C1, C2, C3 = D('2.3'), D('2.9'), D('3.8')
THETA = D('5.66')
L3 = 100000
LN3_LIT = D('1.0986122886681098')


def betas(L):
    """(list beta_0..beta_m as intervals, m) for given L (int/Decimal)"""
    z = I(L) / V
    b = [z, z / C1, z / C1 / C2]
    while True:
        nb = b[-1] / C3
        if nb.lo >= THETA:
            b.append(nb)
        elif nb.hi < THETA:
            break
        else:
            raise ValueError('beta ambiguous vs theta')
    return b, len(b) - 1


def fl(x):
    return float(x.hi)


def main():
    t0 = time.time()
    primes = sieve(W)
    # sample L for the cell-style cross-check (incl. just before/after each change of m)
    c12 = C1 * C2
    trans = [float(THETA * c12 * C3 ** j * V) for j in range(3, 8)]      # L at which m becomes j+2
    samples = [100000, 100565, 120000, 150000, 196000, 197000, 200000, 300000, 500000, 747000, 748500,
               1000000, 2000000, 2841000, 2843000, 5000000, 10000000]
    cells = []
    for L in samples:
        b, m = betas(L)
        ly = CN.divide(D(L), U)
        lits = [CN.create_decimal(x.lo).quantize(D('1e-25')) for x in b]
        blocks = []
        for i in range(1, m + 1):
            blocks.append([lits[i - 1], lits[i], i])
        blocks.append([lits[m], LN3_LIT, m + 3])
        cells.append({'k': K, 'La': D(L), 'Lb': D(L), 'ly': ly.quantize(D('1e-25')), 'Q2': 0, 'blocks': blocks, 'm': m})
    idxs = {}
    notes = []
    for c in cells:
        for lhi, llo, a in c['blocks']:
            for lb in (lhi, llo):
                if lb not in idxs:
                    idxs[lb] = boundary_index(primes, lb, notes, 'tailcell')
        if c['ly'] not in idxs:
            idxs[c['ly']] = boundary_index(primes, c['ly'], notes, 'tailcell y')
    need = set(v[0] for v in idxs.values())
    tab = Table(primes, need)
    T = Table
    print('table built %.1fs' % (time.time() - t0))
    g_tab = tab.rng(T.G, 0, tab.np)          # sum_{3<=q<W} 1/(q-1)
    lv_tab = tab.rng(T.LV, 0, tab.np)        # -sum log(1-g)
    q_tab = tab.rng(T.INVQ, 0, tab.np)       # sum 1/q
    print('g_tab = %.15f   lv_tab = %.15f   sum 1/q = %.15f' % (fl(g_tab), fl(lv_tab), fl(q_tab)))

    lam = I(K + 1) - I(U)
    z3 = I(L3) / V
    b3, m3 = betas(L3)
    print('L3 = %d: zeta = %s, betas = %s, m = %d' % (L3, fl(z3), ['%.4f' % fl(x) for x in b3], m3))
    ok = True
    # ---------------- (T1)
    Itop = (I(V) / I(U)).ln() - 1 + I(U) / V
    eps_top = (I(1) - I(U) / V) / (z3 * z3) + I(3) / (z3.exp() - 1)
    loss_top = (Itop + eps_top) / lam
    print('(T1) I = %.15f  eps_top = %.6e  loss_top = (I+eps_top)/lam = %.15f' % (fl(Itop), fl(eps_top), fl(loss_top)))
    # ---------------- (T2)
    losses12 = []
    for i, ci in ((1, C1), (2, C2)):
        bi, bim = b3[i], b3[i - 1]
        eps = I(1) / (2 * bi * bi) + I(1) / (2 * bim * bim)
        tau = I(1) / (bi.exp() - 2)
        Lup = I((I(ci).ln() + eps + tau).hi)
        Llo = I((I(ci).ln() - eps).lo)
        s2 = I(tau.hi)
        a = i
        J = 2 * a + 1
        eJ = Lup.ipow(J) / factorial(J)
        Vlo = I((-(Lup + tau)).exp().lo)
        e2a_up = Lup.ipow(2 * a) / factorial(2 * a)
        cond = e2a_up.hi <= Vlo.lo
        vp = I(1)
        for j in range(1, 2 * a, 2):
            vp = vp - Lup.ipow(j) / factorial(j)
        for j in range(2, 2 * a + 1, 2):
            t = Llo.ipow(j) / factorial(j) - s2 * Lup.ipow(j - 2) / (2 * factorial(j - 2))
            if t.lo > 0:
                vp = vp + I(t.lo)
        Vlb = I(max(vp.lo, Vlo.lo)) if cond else Vlo
        loss = I(eJ.hi) / Vlb
        loss_noVplus = I(eJ.hi) / Vlo
        losses12.append(loss)
        print('(T2) i=%d: eps=%.3e tau=%.3e  Lam in [%.12f, %.12f]  e_{2a+1}<=%.12f  V>=%.12f  cond e_{2a}<=V: %s (%.6f <= %.6f)  V+>=%.12f  loss=%.15f  (no-V+ variant %.12f)'
              % (i, fl(eps), fl(tau), float(Llo.lo), fl(Lup), fl(eJ), float(Vlo.lo), cond, fl(e2a_up), float(Vlo.lo), float(vp.lo), fl(loss), fl(loss_noVplus)))
        ok &= cond
    # ---------------- (T3)
    ethm2 = I(THETA).exp() - 2
    Lbar = I(C3).ln() + (I(1) / (2 * I(THETA) * I(THETA))) * (I(1) + I(1) / (I(C3) * I(C3))) + I(1) / ethm2
    ef = (Lbar + I(1) / ethm2).exp()
    t = {i: Lbar.ipow(2 * i + 1) / factorial(2 * i + 1) * ef for i in (3, 4, 5, 6, 7, 8)}
    ratio = Lbar * Lbar / 156
    S3 = t[3] + t[4] + t[5] / (I(1) - ratio)
    S3_direct = t[3] + t[4] + t[5] + t[6] + t[7] + t[8]
    print('(T3) e^theta = %.6f (>286.5: %s)  Lbar = %.15f  t3=%.6e t4=%.6e t5=%.6e  ratio=%.6f  S3 = %.15f  (t3..t8 direct: %.15f)'
          % (fl(I(THETA).exp()), I(THETA).exp().lo > D('286.5'), fl(Lbar), fl(t[3]), fl(t[4]), fl(t[5]), fl(ratio), fl(S3), fl(S3_direct)))
    ok &= I(THETA).exp().lo > 286
    # ---------------- (T4)
    c3t = I(C3) * I(THETA)
    brF = (c3t / LNW).ln() + I(1) / (2 * LNW * LNW) + I(1) / (2 * c3t * c3t) + I(1) / I(W - 2)
    LF = g_tab + brF
    lVF = lv_tab + brF + I(1) / I(W - 2)
    lossF = LF.ipow(17) / factorial(17) * lVF.exp()
    print('(T4) c3*theta = %.6f  bracket = %.12f  Lambda_F = %.15f  lV_F = %.15f  loss_F = %.15e   (17 > Lambda_F: %s)'
          % (fl(c3t), fl(brF), fl(LF), fl(lVF), fl(lossF), LF.hi < 17))
    ok &= LF.hi < 17
    # ---------------- (T5)
    eta = loss_top + losses12[0] + losses12[1] + S3 + lossF
    brk = I(1) - eta
    print('(T5) eta_bar = %.15f   1 - eta_bar = %.15f     [A5: 0.9636187649550683 / 0.036381234081312885]' % (fl(eta), float(brk.lo)))
    ok &= eta.hi < 1
    # ---------------- (T6)
    kappa = I(1) / (2 * LNW * LNW) + I(1) / (2 * z3 * z3) + I(2) / I(W - 2)
    CV = LNW * (-(lv_tab + kappa)).exp()
    print('(T6) kappa = %.12e  C_V = %.15f     [A5: 0.739875615814428]' % (fl(kappa), float(CV.lo)))
    LHS = CV * V * brk
    print('(T7) LHS = C_V v (1-eta_bar) = %.15f  log = %.12f     [A5: 0.6729396992500056 / -0.3960995532774198]' % (float(LHS.lo), lnf(LHS.lo)))
    # ---------------- (T9)
    x = I(1) / I(C3)
    rho = I(2) + I(4) / I(C1) + (I(1) / (I(C1) * I(C2))) * 2 * (x / ((I(1) - x) * (I(1) - x)) + I(3) / (I(1) - x))
    # direct partial sum as a second evaluation of rho
    rho_d = I(2) + I(4) / I(C1)
    Pi = I(C1) * I(C2)
    for i in range(3, 200):
        rho_d = rho_d + I(2 * i) / Pi
        Pi = Pi * I(C3)
    dE = I(1) / 2 - I(1) / I(U) - rho / V
    print('(T9) rho = %.15f (partial sum to i=199: %.15f)  delta_E = %.15f     [A5: 5.105284097752838 / 0.010074350375600782]' % (fl(rho), fl(rho_d), float(dE.lo)))
    ok &= dE.lo > 0
    twoplus = I(2) + I(1) / lam

    def mbar(L):
        return I(2) + ((I(L) / V) / (I(THETA) * I(C1) * I(C2))).ln() / I(C3).ln()

    def rhs_terms(L):
        """the three terms of RHS (T), each multiplied by L^2; returns logs (intervals)"""
        Li = I(L)
        z = Li / V
        mb = mbar(L)
        kap = I(1) / (2 * LNW * LNW) + I(1) / (2 * z * z) + I(2) / I(W - 2)
        l1 = (D('0.2') * Li + 4).ln() + twoplus.ln() - dE * Li + 2 * (mb + 3) * c3t + 2 * Li.ln()
        l2 = (Li / LN2 + 1).ln() - Li + 2 * Li.ln()
        l3 = (z / LNW).ln() - lam.ln() + g_tab + kap - (z.exp() - 1).ln() + 2 * Li.ln()
        return l1, l2, l3, mb

    def logsumexp(ls):
        mx = max(l.hi for l in ls)
        s = I(0)
        for l in ls:
            s = s + (l - mx).exp()
        return s.ln() + mx

    l1, l2, l3, mb = rhs_terms(L3)
    lR = logsumexp([l1, l2, l3])
    print('(T) at L3: mbar = %.12f  log(term1 L^2) = %.9f  log(term2 L^2) = %.6f  log(term3 L^2) = %.6f  log(RHS L^2) = %.9f     [A5: mbar 5.492885514595854, lRHS_L2 -608.1947065487319]'
          % (fl(mb), fl(l1), fl(l2), fl(l3), fl(lR)))
    okT = lR.hi < I(LHS.lo).ln().lo
    print('(T) holds at L3: %s  (log LHS - log RHS = %.6f)' % (okT, lnf(LHS.lo) - fl(lR)))
    ok &= okT
    slope = (I(3) + 2 * c3t / I(C3).ln()) / L3 - dE
    print('slope bound at L3 = %.15f     [A5: -0.009722133404603976]' % fl(slope))
    ok &= slope.hi < 0
    # side conditions used in (T9)
    ellmax = I(1) / I(U) + (rho + 1) / V + 2 * (mb + 3) * c3t / L3
    print('log m / L <= %.12f at L3 (must be <= 1)     [A5: 0.5335789492573578]' % fl(ellmax))
    ok &= ellmax.hi <= 1
    # ---------------- grid: monotonicity + side conditions
    NG = 400
    grid = [CN.multiply(D(L3), CN.power(D(100), CN.divide(D(j), D(NG)))) for j in range(NG + 1)]
    prev = None
    mono_ok = True
    side_ok = True
    worst = None
    for L in grid:
        l1, l2, l3, mb = rhs_terms(L)
        if prev is not None:
            for a, b in zip(prev, (l1, l2, l3)):
                if not b.hi < a.lo:
                    mono_ok = False
                    print('NOT decreasing near L=%s' % L)
        prev = (l1, l2, l3)
        Li = I(L)
        b, m = betas(L)
        # m >= 5, m <= mbar, theta <= beta_m < c3*theta, log m <= L, c0 + c1*L <= 0.2L+4, N/L^2 >= 3
        c0 = Li / (8 * PI) + I(1) / (4 * PI) + I(6) / Li
        c1 = I(1) / (2 * PI) + I(3) / Li
        conds = [m >= 5, m <= mb.hi, b[m].lo >= THETA, b[m].hi < c3t.lo,
                 (I(1) / I(U) + (rho + 1) / V + 2 * (mb + 3) * c3t / Li).hi <= 1,
                 (c0 + c1 * Li).hi <= (D('0.2') * Li + 4).lo,
                 ((I(3) + 2 * c3t / I(C3).ln()) / Li - dE).hi < 0,
                 b[2].lo >= THETA]
        if not all(conds):
            side_ok = False
            print('side condition fails at L=%s: %s' % (L, conds))
        lR = logsumexp([l1, l2, l3])
        if not lR.hi < I(LHS.lo).ln().lo:
            side_ok = False
            print('(T) FAILS at L=%s' % L)
    print('grid of %d log-spaced L in [1e5, 1e7]: each RHS term*L^2 strictly decreasing: %s ; side conditions + (T) at every grid point: %s' % (NG + 1, mono_ok, side_ok))
    ok &= mono_ok and side_ok
    for L in (100000, 200000, 500000, 1000000, 10000000):
        l1, l2, l3, mb = rhs_terms(L)
        print('   L=%-9d m=%d mbar=%.4f  log(term1 L^2)=%.3f  log(term2 L^2)=%.3f  log(term3 L^2)=%.3f' % (L, betas(L)[1], fl(mb), fl(l1), fl(l2), fl(l3)))
    print('m transitions (L where m becomes 5,6,7,8,9): %s' % ['%.1f' % x for x in trans])
    # ---------------- cross-check with the cell verifier (I)
    print('cross-check: tail parameters as one-point cells through check_cell (inequality (I)):')
    xok = True
    for c in cells:
        r = check_cell(tab, c, K, idxs)
        flag = r['ok'] and r['eta'] <= fl(eta)
        xok &= flag
        print('   L=%-9s m=%d  eta(L)=%.9f (<= eta_bar %.9f: %s)  1-eta=%.6f  losses=%s  logVlb=%.4f (tail lower bd log(C_V/zeta)=%.4f)  margin(I)=%.3f  ok=%s  vcase=%s kinds=%s'
              % (c['La'], c['m'], r['eta'], fl(eta), r['eta'] <= fl(eta), r['brk'], ['%.3g' % x for x in r['losses']],
                 r['logVlb'], lnf(CV.lo) - float((I(c['La']) / V).ln().hi), r['margin'], r['ok'], ''.join(v[0] if v != 'V+' else '+' for v in r['vcase']), ''.join(k[0] for k in r['kinds'])))
        for n in r['notes']:
            print('      NOTE', n)
    ok &= xok
    print('TAIL VERDICT (k=%d): %s   (%.1fs)   [the bracketed A5 reference values in this log are those of k=4]' % (K, 'ALL CHECKS PASS' if ok else 'FAILURE', time.time() - t0))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
