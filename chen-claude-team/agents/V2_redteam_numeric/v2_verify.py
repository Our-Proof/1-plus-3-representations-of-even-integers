#!/usr/bin/env python3
"""
V2_redteam_numeric -- independent verifier for inequality (I) of THEOREM.md (seat A5).

Written from THEOREM.md sections 4-6 only (wsieve.py NOT consulted).
Arithmetic: Python `decimal`, 50 significant digits, outward-rounded interval arithmetic
(class I).  Table sums over odd primes < W = 10^7 are accumulated at 55 digits and padded
by +-1e-35 (rigorous: < 7e5 terms, each op error < 1e-45 absolute).

usage:  python v2_verify.py K [cells.json] [--only i,j,...] [--tag TAG]
writes: v2_cells_k{K}{TAG}.csv, prints summary.
"""
import sys, json, time, bisect, os
from decimal import (Decimal as D, Context, ROUND_FLOOR, ROUND_CEILING,
                     ROUND_HALF_EVEN, getcontext, setcontext)
from math import comb, factorial

P = 50
EM = 10 ** 15
CD = Context(prec=P, rounding=ROUND_FLOOR, Emax=EM, Emin=-EM)
CU = Context(prec=P, rounding=ROUND_CEILING, Emax=EM, Emin=-EM)
CN = Context(prec=P + 6, rounding=ROUND_HALF_EVEN, Emax=EM, Emin=-EM)
setcontext(Context(prec=P + 6, rounding=ROUND_HALF_EVEN, Emax=EM, Emin=-EM))
ONE = D(1)
REL = D('1e-53')          # widening for exp/ln results computed at 56 digits


def _widen(v):
    e = CN.multiply(v.copy_abs(), REL)
    return CD.subtract(v, e), CU.add(v, e)


class I:
    """closed interval [lo, hi] with outward rounding"""
    __slots__ = ('lo', 'hi')

    def __init__(s, lo, hi=None):
        if hi is None:
            hi = lo
        if isinstance(lo, float) or isinstance(hi, float):
            raise TypeError('no floats')
        s.lo = CD.create_decimal(lo)
        s.hi = CU.create_decimal(hi)
        if s.lo > s.hi:
            raise ValueError('empty interval')

    @staticmethod
    def raw(lo, hi):
        r = I.__new__(I)
        r.lo = lo
        r.hi = hi
        return r

    def __add__(a, b):
        b = _c(b)
        return I.raw(CD.add(a.lo, b.lo), CU.add(a.hi, b.hi))
    __radd__ = __add__

    def __neg__(a):
        return I.raw(a.hi.copy_negate(), a.lo.copy_negate())

    def __sub__(a, b):
        b = _c(b)
        return I.raw(CD.subtract(a.lo, b.hi), CU.subtract(a.hi, b.lo))

    def __rsub__(a, b):
        return _c(b) - a

    def __mul__(a, b):
        b = _c(b)
        if a.lo >= 0 and b.lo >= 0:
            return I.raw(CD.multiply(a.lo, b.lo), CU.multiply(a.hi, b.hi))
        c = [(x, y) for x in (a.lo, a.hi) for y in (b.lo, b.hi)]
        return I.raw(min(CD.multiply(x, y) for x, y in c),
                     max(CU.multiply(x, y) for x, y in c))
    __rmul__ = __mul__

    def inv(a):
        if not a.lo > 0:
            raise ZeroDivisionError('interval not > 0: %s' % a)
        return I.raw(CD.divide(ONE, a.hi), CU.divide(ONE, a.lo))

    def __truediv__(a, b):
        return a * _c(b).inv()

    def __rtruediv__(a, b):
        return _c(b) * a.inv()

    def exp(a):
        return I.raw(_widen(CN.exp(a.lo))[0], _widen(CN.exp(a.hi))[1])

    def ln(a):
        if not a.lo > 0:
            raise ValueError('ln of non-positive interval')
        return I.raw(_widen(CN.ln(a.lo))[0], _widen(CN.ln(a.hi))[1])

    def sqrt(a):
        return I.raw(_widen(CN.sqrt(a.lo))[0], _widen(CN.sqrt(a.hi))[1])

    def ipow(a, n):
        assert isinstance(n, int) and n >= 0 and a.lo >= 0
        r = I(1)
        b = a
        while n:
            if n & 1:
                r = r * b
            n >>= 1
            if n:
                b = b * b
        return r

    def __repr__(s):
        return '[%s, %s]' % (s.lo, s.hi)

    def f(s):
        return float(s.hi)


def _c(x):
    if isinstance(x, I):
        return x
    return I(x)


def imax(a, b):
    """max of two lower-bound-type intervals (used only on lower bounds)"""
    return I.raw(max(a.lo, b.lo), max(a.hi, b.hi))


def lnf(x):
    """float(log x) for a positive Decimal of arbitrary exponent"""
    return float(CN.ln(x))


PI = I(D('3.14159265358979323846264338327950288419716939937510'),
       D('3.14159265358979323846264338327950288419716939937511'))
LN2 = I(2).ln()
LN3 = I(3).ln()
W = 10 ** 7
LNW = I(W).ln()
PAD = D('1e-35')
NQ = 13     # number of prefix-sum channels
# sensitivity knobs (defaults = THEOREM.md): inflate the Rosser-Schoenfeld error term eps by a factor,
# replace the constant 3/2 of (RS-b), inflate both Lemma-A constants c0, c1 by a factor
EPSF = D(os.environ.get('V2_EPS_FACTOR', '1'))
PIC = D(os.environ.get('V2_PI_CONST', '1.5'))
GRHF = D(os.environ.get('V2_GRH_FACTOR', '1'))


def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b'\x00\x00'
    i = 2
    while i * i <= n:
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
        i += 1
    return [i for i in range(3, n) if s[i]]     # odd primes 3 <= q < n


class Table:
    """prefix sums over odd primes q < W at a set of requested indices"""
    # channels
    INVQ, G, G2, LV, ELL, A, AL, L, L2, T2, T2L, T3, CNT = range(NQ)

    def __init__(s, primes, need):
        s.pr = primes
        s.np = len(primes)
        need = sorted(set(need) | {0, s.np})
        s.snap = {}
        acc = [D(0)] * (NQ - 1)
        add, div, mul, ln, sub = CN.add, CN.divide, CN.multiply, CN.ln, CN.subtract
        pos = 0
        ni = 0
        nn = len(need)
        t0 = time.time()
        for i in range(s.np + 1):
            if ni < nn and need[ni] == i:
                s.snap[i] = tuple(acc)
                ni += 1
            if i == s.np:
                break
            q = primes[i]
            dq = D(q)
            q1 = D(q - 1)
            lq = ln(dq)
            g = div(ONE, q1)
            g2 = mul(g, g)
            lv = sub(ln(q1), ln(D(q - 2)))
            qg2 = mul(dq, g2)             # q/(q-1)^2
            t2 = div(g, dq)               # 1/(q(q-1))
            acc[0] = add(acc[0], div(ONE, dq))
            acc[1] = add(acc[1], g)
            acc[2] = add(acc[2], g2)
            acc[3] = add(acc[3], lv)
            acc[4] = add(acc[4], mul(lq, sub(ONE, g)))      # log q (q-2)/(q-1)
            acc[5] = add(acc[5], qg2)
            acc[6] = add(acc[6], mul(lq, qg2))
            acc[7] = add(acc[7], lq)
            acc[8] = add(acc[8], mul(lq, lq))
            acc[9] = add(acc[9], t2)
            acc[10] = add(acc[10], mul(lq, t2))
            acc[11] = add(acc[11], div(t2, dq))             # 1/(q^2(q-1))
        s.build_time = time.time() - t0

    def rng(s, ch, i0, i1):
        """interval enclosing sum of channel ch over primes[i0:i1]"""
        assert 0 <= i0 <= i1 <= s.np
        if ch == Table.CNT:
            return I(i1 - i0)
        if i0 == i1:
            return I(0)
        d = CN.subtract(s.snap[i1][ch], s.snap[i0][ch])
        return I.raw(max(CD.subtract(d, PAD), D(0)), CU.add(d, PAD))


def boundary_index(primes, lb, notes, what):
    """number of odd table primes q < b := exp(lb).  Returns (idx, bI, exact3)"""
    if (I(lb) - LN3).hi.copy_abs() < D('1e-12') and (I(lb) - LN3).lo.copy_abs() < D('1e-12'):
        # the theorem states b_{r+1} = 3 exactly; the JSON literal is float(log 3)
        return 0, I(3), True
    bI = I(lb).exp()
    if bI.lo >= W:
        return len(primes), bI, False
    flo = int(bI.lo.to_integral_value(rounding=ROUND_FLOOR))
    fhi = int(bI.hi.to_integral_value(rounding=ROUND_FLOOR))
    if flo != fhi:
        notes.append('AMBIGUOUS boundary %s: exp(%s) straddles integer %d' % (what, lb, fhi))
    idx = bisect.bisect_right(primes, flo)       # primes <= floor(b)  (b non-integer)
    # near-prime diagnostics (relative 1e-9, where float code could mis-assign)
    for j in (idx - 1, idx):
        if 0 <= j < len(primes):
            q = primes[j]
            rel = CN.divide(CN.subtract(bI.lo, D(q)), D(q)).copy_abs()
            if rel < D('1e-9'):
                notes.append('NEAR-PRIME boundary %s: exp(%s) within %.3g (rel) of prime %d'
                             % (what, lb, float(rel), q))
    return idx, bI, False


def eps_rs(la, lb):
    """eps(a,b) = 1/(2 log^2 a) + 1/(2 log^2 b); la, lb intervals of logs"""
    return ((I(1) / (2 * la * la)) + (I(1) / (2 * lb * lb))) * EPSF


def block_data(tab, lhi, llo, a, ihi, ilo, hiI, loI, notes):
    """All per-block quantities of (B1)-(B6).  Returns dict of intervals (enclosures or
    one-sided bounds as named)."""
    pr = tab.pr
    T = Table
    J = 2 * a + 1
    r = {'a': a}
    in_tab = hiI.hi <= W
    out = loI.lo >= W
    lhiI, lloI = I(lhi), I(llo)
    if in_tab:
        n = ihi - ilo
        Lam = tab.rng(T.G, ilo, ihi)
        s2 = tab.rng(T.G2, ilo, ihi)
        lV = tab.rng(T.LV, ilo, ihi)
        Lell = tab.rng(T.ELL, ilo, ihi)
        r['kind'] = 'tab'
    else:
        if out:
            la = lloI
            lo_m2 = loI - 2
            tabG = tabG2 = tabLV = I(0)
            r['kind'] = 'out'
        else:   # straddles W: table part [lo, W) + analytic part [W, hi)
            la = LNW
            lo_m2 = I(W - 2)
            tabG = tab.rng(T.G, ilo, tab.np)
            tabG2 = tab.rng(T.G2, ilo, tab.np)
            tabLV = tab.rng(T.LV, ilo, tab.np)
            r['kind'] = 'straddle'
        if not la.lo > D('5.66'):       # log 286 = 5.656
            raise ValueError('RS range violated')
        LL = (lhiI / la).ln()
        ep = eps_rs(la, lhiI)
        corr = I(1) / lo_m2
        Lam_out = I.raw((LL - ep).lo, (LL + ep + corr).hi)
        if Lam_out.lo < 0:
            Lam_out = I.raw(D(0), Lam_out.hi)
        Lam = tabG + Lam_out
        s2 = tabG2 + I.raw(D(0), corr.hi)
        lV = tabLV + I.raw(D(0), (Lam_out + corr).hi)
        n = None
    r['Lam'] = Lam
    r['s2'] = s2
    r['lV'] = lV
    V_lo = (-I(lV.hi)).exp()        # lower bound for V(B)
    V_lo = I(V_lo.lo)
    r['V_lo'] = V_lo
    exact = in_tab and n <= 400
    r['exact'] = exact
    r['n'] = n
    if exact:
        elo = [D(0)] * (J + 2)
        ehi = [D(0)] * (J + 2)
        elo[0] = ehi[0] = D(1)
        cntp = 0
        for q in pr[ilo:ihi]:
            glo = CD.divide(ONE, D(q - 1))
            ghi = CU.divide(ONE, D(q - 1))
            cntp += 1
            for j in range(min(J, cntp), 0, -1):
                elo[j] = CD.add(elo[j], CD.multiply(glo, elo[j - 1]))
                ehi[j] = CU.add(ehi[j], CU.multiply(ghi, ehi[j - 1]))
        eJ = I.raw(elo[J], ehi[J])
        e2a = I.raw(elo[2 * a], ehi[2 * a])
        # alternating sum, lower bound: even terms lo, odd terms hi
        vp_lo = D(0)
        vp_hi = D(0)
        sume = D(0)
        for j in range(0, 2 * a + 1):
            if j % 2 == 0:
                vp_lo = CD.add(vp_lo, elo[j])
                vp_hi = CU.add(vp_hi, ehi[j])
            else:
                vp_lo = CD.subtract(vp_lo, ehi[j])
                vp_hi = CU.subtract(vp_hi, elo[j])
            sume = CU.add(sume, ehi[j])
        Vplus = I.raw(vp_lo, vp_hi)
        r['sum_abs_e'] = sume      # for cancellation diagnostics
        r['Vplus'] = Vplus
    else:
        eJ = I.raw(D(0), (I(Lam.hi).ipow(J) / factorial(J)).hi)
        e2a = I.raw(D(0), (I(Lam.hi).ipow(2 * a) / factorial(2 * a)).hi)
        Lup, Llo = I(Lam.hi), I(Lam.lo)
        vp = I(1)
        for j in range(1, 2 * a, 2):
            vp = vp - Lup.ipow(j) / factorial(j)
        for j in range(2, 2 * a + 1, 2):
            t = Llo.ipow(j) / factorial(j) - I(s2.hi) * Lup.ipow(j - 2) / (2 * factorial(j - 2))
            if t.lo > 0:
                vp = vp + I(t.lo)
        Vplus = I.raw(vp.lo, vp.lo)
        r['Vplus'] = Vplus
    r['eJ'] = eJ
    r['e2a'] = e2a
    # (B4) Vlb
    if a == 0:
        Vlb = I(1)
        r['vcase'] = 'a0'
    else:
        cond = e2a.hi <= V_lo.lo
        r['cond_L3'] = cond
        if cond and Vplus.lo > V_lo.lo:
            Vlb = I(Vplus.lo)
            r['vcase'] = 'V+'
        else:
            Vlb = V_lo
            r['vcase'] = 'V'
    r['Vlb'] = Vlb
    r['loss'] = I(eJ.hi) / Vlb
    # (B5) counts, (B6) ell-sums
    if in_tab:
        cnt = I(sum(comb(n, j) for j in range(0, 2 * a + 1)))
        odd = I(comb(n, 2 * a + 1))
        U = Lell * I(sum(comb(n - 1, j - 1) for j in range(1, 2 * a + 1))) if n >= 1 else I(0)
        Uodd = Lell * I(comb(n - 1, 2 * a)) if n >= 1 else I(0)
        r['n_up'] = I(n)
    else:
        nup = (hiI / lhiI) * (I(1) + PIC / lhiI)
        nup = I(nup.hi)
        cnt = I(0)
        U = I(0)
        pw = I(1)
        for j in range(0, 2 * a + 1):
            term = pw / factorial(j)
            cnt = cnt + term
            U = U + term * j
            pw = pw * nup
        U = U * lhiI
        odd = pw / factorial(2 * a + 1)       # pw = nup^(2a+1)
        Uodd = odd * (2 * a + 1) * lhiI
        r['n_up'] = nup
    r['cnt'] = cnt
    r['odd'] = odd
    r['U'] = U
    r['Uodd'] = Uodd
    return r


def check_cell(tab, c, k, idxs, want_detail=False):
    notes = []
    La, Lb, ly, Q2, blocks = c['La'], c['Lb'], c['ly'], c['Q2'], c['blocks']
    pr = tab.pr
    T = Table
    LaI, LbI, lyI = I(La), I(Lb), I(ly)
    lz = blocks[0][0]
    lzI = I(lz)
    res = {}
    # ---- side conditions of section 4
    side = True
    if not (isinstance(Q2, int) and Q2 >= 0):
        notes.append('Q2 not a nonneg integer'); side = False
    if not La <= Lb:
        notes.append('La > Lb'); side = False
    if not (lzI.lo > LN3.hi and lz < ly):
        notes.append('need 3 < z1 < y'); side = False
    lam = I(k + 1) - LbI / lyI
    if not lam.lo > 0:
        notes.append('lambda <= 0'); side = False
    for bi, (lhi, llo, a) in enumerate(blocks):
        if not (isinstance(a, int) and a >= 0):
            notes.append('a_i not nonneg integer'); side = False
        if not llo < lhi:
            notes.append('block %d not decreasing' % bi); side = False
        if bi + 1 < len(blocks) and blocks[bi + 1][0] != llo:
            notes.append('block %d/%d boundary literals differ' % (bi, bi + 1)); side = False
    last_lo = blocks[-1][1]
    # ---- blocks
    bds = []
    for bi, (lhi, llo, a) in enumerate(blocks):
        ihi, hiI, _ = idxs[lhi]
        ilo, loI, ex3 = idxs[llo]
        if bi == len(blocks) - 1 and not ex3:
            notes.append('last block does not end at 3'); side = False
        if bi != len(blocks) - 1 and ex3:
            notes.append('interior boundary equals 3'); side = False
        bds.append(block_data(tab, lhi, llo, a, ihi, ilo, hiI, loI, notes))
    # partition check: table primes below z1 are covered exactly once
    iz, zI, _ = idxs[lz]
    covered = 0
    for bi, (lhi, llo, a) in enumerate(blocks):
        covered += idxs[lhi][0] - idxs[llo][0]
    if covered != iz or idxs[last_lo][0] != 0:
        notes.append('PARTITION FAILURE: covered %d of %d table primes < z1' % (covered, iz)); side = False
    # ---- weighted block (B7)
    yI = lyI.exp()
    y_in = yI.hi <= W
    z_out = zI.lo >= W
    if y_in:
        iy = idxs[ly][0]
    else:
        iy = tab.np
    iq = min(max(bisect.bisect_right(pr, Q2), iz), iy)       # primes q <= Q2, q < W
    inv_ly = I(1) / lyI
    Sa = tab.rng(T.A, iz, iy); Sal = tab.rng(T.AL, iz, iy)
    Sc = tab.rng(T.CNT, iz, iy); Sl = tab.rng(T.L, iz, iy); Sl2 = tab.rng(T.L2, iz, iy)
    A1 = Sa - Sal * inv_ly
    C1 = Sc - Sl * inv_ly
    WL1 = Sl - Sl2 * inv_ly
    Sc2 = tab.rng(T.CNT, iz, iq); Sl_2 = tab.rng(T.L, iz, iq); Sl2_2 = tab.rng(T.L2, iz, iq)
    C2 = Sc2 - Sl_2 * inv_ly
    WL2 = 2 * (Sl_2 - Sl2_2 * inv_ly)
    A1_tab = A1
    if not y_in:
        lap = lzI if z_out else LNW
        apI = zI if z_out else I(W)
        wap = I(1) - lap * inv_ly
        sw = (lyI / lap).ln() - 1 + lap * inv_ly + EPSF * wap / (lap * lap)
        A1o = sw + I(3) / (apI - 1)
        pc1 = 1 + PIC          # (1+c): 2.5, 16(1+c) = 40, 2(1+c) = 5 for c = 3/2
        C1o = inv_ly * (yI * inv_ly + pc1 * yI * inv_ly * inv_ly
                        + 16 * pc1 * yI * inv_ly.ipow(3) + 2 * pc1 * yI.sqrt() / lap.ipow(3))
        WL1o = lyI * C1o
        A1 = A1 + I.raw(D(0), A1o.hi)
        C1 = C1 + I.raw(D(0), C1o.hi)
        WL1 = WL1 + I.raw(D(0), WL1o.hi)
    # ---- Triv (B8)
    if z_out:
        Triv = I(1) / (zI - 1)
        S1q = tab.rng(T.INVQ, 0, tab.np) + (lzI / LNW).ln() + eps_rs(LNW, lzI)
    else:
        Triv = tab.rng(T.T3, iz, iq) + (tab.rng(T.T2, iq, iy) - tab.rng(T.T2L, iq, iy) * inv_ly)
        if not y_in:
            Triv = Triv + I(1) / I(W - 1)
        S1q = tab.rng(T.INVQ, 0, iz)
    Bq = (I(S1q.hi).exp() * I(Triv.hi)) / lam
    # ---- eta, Vlb
    eta = A1 / lam
    Vlb = I(1)
    for b in bds:
        eta = eta + b['loss']
        Vlb = Vlb * b['Vlb']
    brk = I(1) - eta                 # 1 - eta, lower bound is brk.lo
    # ---- T, W
    r = len(bds)
    cnts = [b['cnt'] for b in bds]
    def prod_except(ex):
        p = I(1)
        for j in range(r):
            if j not in ex:
                p = p * cnts[j]
        return p
    T0 = prod_except(())
    Dstar = T0
    W0 = I(0)
    SellD = I(0)        # sum_{d in D_i*} ell(d), exact form (j != i)
    SellD_mirror = I(0) # theorem's (B6) form (#D_i*)(sum_j lbar_j + lbar_odd_i), includes j = i
    pe = [prod_except((i,)) for i in range(r)]
    for i in range(r):
        Dstar = Dstar + bds[i]['odd'] * pe[i]
        W0 = W0 + bds[i]['U'] * pe[i]
    for i in range(r):
        s = bds[i]['Uodd'] * pe[i]
        for j in range(r):
            if j != i:
                s = s + bds[i]['odd'] * bds[j]['U'] * prod_except((i, j))
        SellD = SellD + s
        # mirror: add the j = i term   odd_i * U_i * prod_{l != i} cnt_l / cnt_i
        SellD_mirror = SellD_mirror + s + bds[i]['odd'] * bds[i]['U'] * pe[i] / cnts[i]
    calT = Dstar + (C1 + C2) * T0 / lam
    wtop = ((C1 + C2) * W0 + (WL1 + WL2) * T0) / lam
    calW = W0 + SellD + wtop
    calW_m = W0 + SellD_mirror + wtop
    # ---- (I)
    c0 = (LaI / (8 * PI) + I(1) / (4 * PI) + I(6) / LaI) * GRHF
    c1 = (I(1) / (2 * PI) + I(3) / LaI) * GRHF
    eLa = (-LaI).exp()
    eLa2 = (-LaI / 2).exp()
    li = I(1) / LbI + I(1) / (LbI * LbI) - 3 * eLa
    main = Vlb * brk * li
    LHS = main - Bq
    RHS = (c0 * calT + c1 * calW) * eLa2 + (LaI / LN2 + 1) * eLa
    RHS_m = (c0 * calT + c1 * calW_m) * eLa2 + (LaI / LN2 + 1) * eLa
    ok_eta = eta.hi < 1
    ok = side and ok_eta and LHS.lo > 0 and LHS.lo > RHS.hi
    res.update(ok=ok, side=side, ok_eta=ok_eta, notes=notes,
               lam=float(lam.lo), eta=float(eta.hi), brk=float(brk.lo),
               A1=float(A1.hi), A1_over_lam=float((A1 / lam).hi),
               losses=[float(b['loss'].hi) for b in bds],
               vcase=[b['vcase'] for b in bds], kinds=[b['kind'] for b in bds],
               exact=[b['exact'] for b in bds],
               ns=[(b['n'] if b['n'] is not None else -1) for b in bds],
               Vlbs=[float(b['Vlb'].lo) for b in bds],
               Lams=[(float(b['Lam'].lo), float(b['Lam'].hi)) for b in bds],
               logVlb=lnf(Vlb.lo), logT=lnf(calT.hi), logW=lnf(calW.hi), logWm=lnf(calW_m.hi),
               logT0=lnf(T0.hi), logDstar=lnf(Dstar.hi),
               C1=lnf(C1.hi) if C1.hi > 0 else float('-inf'),
               C2=float(C2.hi), logB=lnf(Bq.hi), Triv=float(Triv.hi), S1q=float(S1q.hi),
               logmain=lnf(main.lo) if main.lo > 0 else float('nan'),
               logLHS=lnf(LHS.lo) if LHS.lo > 0 else float('nan'),
               logRHS=lnf(RHS.hi), logRHSm=lnf(RHS_m.hi))
    res['margin'] = res['logLHS'] - res['logRHS']
    res['margin_m'] = res['logLHS'] - res['logRHSm']
    # interval widths (robustness diagnostics)
    res['relwidth_LHS'] = float(CN.divide(CN.subtract(LHS.hi, LHS.lo), LHS.lo)) if LHS.lo > 0 else float('nan')
    res['width_eta'] = float(CN.subtract(eta.hi, eta.lo))
    if want_detail:
        res['detail'] = dict(bds=bds, lam=lam, A1=A1, A1_tab=A1_tab, C1=C1, C2=C2, WL1=WL1, WL2=WL2,
                             Triv=Triv, S1q=S1q, Bq=Bq, eta=eta, Vlb=Vlb, T0=T0, Dstar=Dstar,
                             W0=W0, SellD=SellD, calT=calT, calW=calW, c0=c0, c1=c1, li=li,
                             main=main, LHS=LHS, RHS=RHS, iz=iz, iy=iy, iq=iq)
    return res


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    k = int(args[0]) if args else 4
    here = os.path.dirname(os.path.abspath(__file__))
    path = args[1] if len(args) > 1 else os.path.join(here, '..', 'A5_pk_fullrange', 'cells_k%d.json' % k)
    only = None
    tag = ''
    for a in sys.argv[1:]:
        if a.startswith('--only='):
            only = [int(x) for x in a[7:].split(',')]
        if a.startswith('--tag='):
            tag = a[6:]
    t0 = time.time()
    cells = json.load(open(path), parse_float=D, parse_int=int)
    print('cells: %d from %s' % (len(cells), path))
    # ------------------------------------------------ coverage checks (exact decimal literals)
    cov_ok = True
    ln4e18 = (I(4) * I(10).ipow(18)).ln()
    print('log(4e18) in [%s, %s]' % (ln4e18.lo, ln4e18.hi))
    if not cells[0]['La'] <= ln4e18.lo:
        cov_ok = False; print('COVERAGE FAIL: first La > log(4e18)')
    print('first La = %s  (log(4e18) - La = %s)' % (cells[0]['La'], CN.subtract(ln4e18.lo, cells[0]['La'])))
    gaps = 0
    for i in range(len(cells) - 1):
        if cells[i + 1]['La'] != cells[i]['Lb']:
            gaps += 1
            if cells[i + 1]['La'] > cells[i]['Lb']:
                cov_ok = False
                print('COVERAGE GAP between cells %d,%d: %s > %s' % (i, i + 1, cells[i + 1]['La'], cells[i]['Lb']))
    print('adjacent La(i+1)==Lb(i) mismatches: %d' % gaps)
    if not cells[-1]['Lb'] >= 100000:
        cov_ok = False; print('COVERAGE FAIL: last Lb < 1e5')
    print('last Lb = %s' % cells[-1]['Lb'])
    for c in cells:
        if c['k'] != k:
            cov_ok = False; print('cell with wrong k')
    print('coverage ok: %s' % cov_ok)
    # ------------------------------------------------ table
    primes = sieve(W)
    print('odd primes < 1e7: %d (pi(1e7)=%d)  sieve %.1fs' % (len(primes), len(primes) + 1, time.time() - t0))
    assert len(primes) + 1 == 664579
    idxs = {}
    allnotes = []
    for ci, c in enumerate(cells):
        for bi, (lhi, llo, a) in enumerate(c['blocks']):
            for lb in (lhi, llo):
                if lb not in idxs:
                    nt = []
                    idxs[lb] = boundary_index(primes, lb, nt, 'cell %d block %d' % (ci, bi))
                    allnotes += nt
        if c['ly'] not in idxs:
            nt = []
            idxs[c['ly']] = boundary_index(primes, c['ly'], nt, 'cell %d y' % ci)
            allnotes += nt
    need = set(v[0] for v in idxs.values())
    for c in cells:
        need.add(bisect.bisect_right(primes, c['Q2']))
    tab = Table(primes, need)
    print('table prefix sums at %d snapshot points: %.1fs' % (len(need), tab.build_time))
    for n in allnotes:
        print('NOTE', n)
    # sanity: Meissel-Mertens check  sum_{p<1e7} 1/p
    s = tab.rng(Table.INVQ, 0, tab.np) + I(1) / 2
    print('sum_{p<1e7} 1/p = %.15f' % float(s.lo))
    # ------------------------------------------------ cells
    rows = []
    nfail = 0
    out = open(os.path.join(here, 'v2_cells_k%d%s.csv' % (k, tag)), 'w')
    cols = ['idx', 'La', 'Lb', 'ok', 'lam', 'eta', 'brk', 'A1', 'logVlb', 'logT', 'logW', 'logWm', 'logT0',
            'logB', 'Triv', 'S1q', 'logmain', 'logLHS', 'logRHS', 'margin', 'margin_m', 'A5margin', 'A5bracket',
            'relwidth_LHS', 'width_eta', 'losses', 'vcase', 'kinds', 'ns']
    out.write(';'.join(cols) + '\n')
    rng = only if only is not None else range(len(cells))
    for ci in rng:
        c = cells[ci]
        r = check_cell(tab, c, k, idxs)
        r.update(idx=ci, La=c['La'], Lb=c['Lb'], A5margin=c.get('margin'), A5bracket=c.get('bracket'))
        rows.append(r)
        if not r['ok']:
            nfail += 1
            print('FAIL cell %d: %s' % (ci, {kk: r[kk] for kk in r if kk != 'detail'}))
        for n in r['notes']:
            print('NOTE cell %d: %s' % (ci, n))
        out.write(';'.join(str(r[cn]) for cn in cols) + '\n')
    out.close()
    npass = len(rows) - nfail
    mm = min(rows, key=lambda r: r['margin'])
    mb = min(rows, key=lambda r: r['brk'])
    print('cells checked: %d  passed: %d  failed: %d' % (len(rows), npass, nfail))
    print('min margin log(LHS/RHS) = %.6f at cell %d (La=%s);  A5 says %.6f' % (mm['margin'], mm['idx'], mm['La'], float(mm['A5margin'])))
    print('min 1-eta = %.8f at cell %d (La=%s); A5 says %.8f' % (mb['brk'], mb['idx'], mb['La'], float(mb['A5bracket'])))
    dm = max(rows, key=lambda r: abs(r['margin'] - float(r['A5margin'])))
    dmm = max(rows, key=lambda r: abs(r['margin_m'] - float(r['A5margin'])))
    db = max(rows, key=lambda r: abs(r['brk'] - float(r['A5bracket'])))
    print('max |margin - A5margin| = %.3e at cell %d (mine %.6f, A5 %.6f)' % (abs(dm['margin'] - float(dm['A5margin'])), dm['idx'], dm['margin'], float(dm['A5margin'])))
    print('max |margin_mirror - A5margin| = %.3e at cell %d' % (abs(dmm['margin_m'] - float(dmm['A5margin'])), dmm['idx']))
    print('max |brk - A5bracket| = %.3e at cell %d (mine %.10f, A5 %.10f)' % (abs(db['brk'] - float(db['A5bracket'])), db['idx'], db['brk'], float(db['A5bracket'])))
    print('min (margin - A5margin) = %.3e ; min (brk - A5bracket) = %.3e' % (
        min(r['margin'] - float(r['A5margin']) for r in rows), min(r['brk'] - float(r['A5bracket']) for r in rows)))
    print('max relative width of LHS interval: %.3e ; max width of eta: %.3e' % (
        max(r['relwidth_LHS'] for r in rows), max(r['width_eta'] for r in rows)))
    print('total time %.1fs' % (time.time() - t0))
    verdict = cov_ok and nfail == 0 and only is None
    print('VERDICT k=%d: %s' % (k, 'ALL CELLS PASS + COVERAGE OK' if verdict else ('partial run' if only is not None and nfail == 0 else 'FAILURE')))
    return 0 if (nfail == 0 and cov_ok) else 1


if __name__ == '__main__':
    sys.exit(main())
