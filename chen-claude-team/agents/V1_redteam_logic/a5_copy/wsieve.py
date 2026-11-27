# -*- coding: utf-8 -*-
"""
wsieve.py -- evaluator for the weighted block-Bonferroni ("Brun composition") sieve
of THEOREM.md.  Pure standard library.  All quantities are computed as rigorous
one-sided bounds in double precision with an explicit outward inflation factor
(UP for upper bounds, DN for lower bounds); final margins are required to be >= 1e-3
relative, far above any accumulated floating point error (see THEOREM.md, section 8).

A "cell" is  (k, La, Lb, ly, Q2, blocks)  meaning:
   all even N with  La <= log N <= Lb,
   y = exp(ly)                       upper end of the weighted (Richert) block,
   blocks = [(lhi_2, llo_2, a_2), ..., (lhi_r, llo_r, a_r)]  (logs of boundaries)
            contiguous from z1 = exp(lhi_2) down to llo_r = log 3,
   Q2 = integer: prime squares q^2 with z1 <= q <= Q2 are treated with the GRH bound,
        all other higher prime powers with the trivial bound.
check_cell returns (ok, log LHS, log RHS, info) for inequality (I) in THEOREM.md; the cell is
verified iff  log LHS > log RHS + 1e-3  and all structural conditions hold.
"""
import math, bisect, sys, os

UP = 1.0 + 1e-9
DN = 1.0 - 1e-9
WLIM = 10 ** 7          # table limit: all primes < WLIM are tabulated
LOGW = math.log(WLIM)

_T = {}


def build_tables():
    if _T:
        return _T
    n = WLIM
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:: i] = bytearray(len(range(i * i, n + 1, i)))
    primes = [i for i in range(3, n) if sieve[i]]          # odd primes < WLIM
    names = ["g", "g2", "lv", "inv", "ell", "a", "al", "lg", "lg2", "sq", "sql", "cu"]
    acc = {nm: [0.0] * (len(primes) + 1) for nm in names}
    s = {nm: 0.0 for nm in names}
    for i, q in enumerate(primes):
        lq = math.log(q)
        g = 1.0 / (q - 1)
        s["g"] += g
        s["g2"] += g * g
        s["lv"] += -math.log1p(-g)
        s["inv"] += 1.0 / q
        s["ell"] += lq * (q - 2) / (q - 1)
        t = q / float((q - 1) * (q - 1))
        s["a"] += t
        s["al"] += t * lq
        s["lg"] += lq
        s["lg2"] += lq * lq
        t2 = 1.0 / (q * (q - 1.0))
        s["sq"] += t2
        s["sql"] += t2 * lq
        s["cu"] += 1.0 / (q * q * (q - 1.0))
        for nm in names:
            acc[nm][i + 1] = s[nm]
    _T["primes"] = primes
    _T.update(acc)
    return _T


def idx(x):
    """number of tabulated odd primes q < x  (x real, x <= WLIM)"""
    return bisect.bisect_left(_T["primes"], x)


# absolute pads for differences of prefix sums (prefix values are < 2e8, so one ulp is < 3e-8;
# the accumulated rounding error of a prefix value is < 7e5 ulp-relative steps * 1.2e-16 * value)
PAD = {"lg": 1e-4, "lg2": 1e-3, "ell": 1e-4, "al": 1e-9, "a": 1e-9, "g": 1e-9, "g2": 1e-9, "lv": 1e-9,
       "inv": 1e-9, "sq": 1e-12, "sql": 1e-12, "cu": 1e-12}


def dsum(name, i0, i1, up=True):
    """one-sided bound for the sum of the tabulated quantity over primes with index i0..i1-1"""
    if i1 <= i0:
        return 0.0
    v = _T[name][i1] - _T[name][i0]
    if up:
        return v * UP + PAD[name]
    return max(0.0, v * DN - PAD[name])


def logsumexp(ls):
    m = max(ls)
    if m == -math.inf:
        return m
    return m + math.log(sum(math.exp(l - m) for l in ls))


def log_binom(n, j):
    if j < 0 or j > n:
        return -math.inf
    return math.lgamma(n + 1) - math.lgamma(j + 1) - math.lgamma(n - j + 1)


_ecache = {}


def esym_exact(i0, i1, J):
    """list [e_0..e_J] of elementary symmetric polynomials of {1/(q-1)} over tabulated primes i0..i1-1"""
    key = (i0, i1, J)
    if key in _ecache:
        return _ecache[key]
    e = [0.0] * (J + 1)
    e[0] = 1.0
    pr = _T["primes"]
    for t in range(i0, i1):
        g = 1.0 / (pr[t] - 1)
        for j in range(min(J, t - i0 + 1), 0, -1):
            e[j] += e[j - 1] * g
    if len(_ecache) > 200000:
        _ecache.clear()
    _ecache[key] = e
    return e


EXACT_MAX = 400     # blocks with at most this many tabulated primes use exact e_j
NO_VPLUS = bool(os.environ.get('A5_NO_VPLUS'))   # diagnostic switch: disable Lemma 3 refinement (use Vlb = V(B))


def block_data(lhi, llo, a):
    """bounds for one Bonferroni block B = {odd primes q : llo <= log q < lhi} with parameter a.
    returns dict:
      eJ    upper bd of e_{2a+1}(B)
      lV    upper bd of -log V(B),  V(B) = prod (1 - 1/(q-1))
      lVp   upper bd of -log of a number Vlb with  V^+_{2a}(S) >= Vlb  for EVERY subset S of B
      lcnt  log upper bd of #{d | P(B): nu(d) <= 2a};  lodd  same for nu(d) = 2a+1
      lbar, lbar_odd   upper bds of the average of ell(d) over those d;  sinv  upper bd of sum 1/q."""
    J = 2 * a + 1
    tab_hi = min(lhi, LOGW)
    L = 0.0        # upper bound of e_1
    Llo = 0.0      # lower bound of e_1
    s2 = 0.0       # upper bound of sum g^2
    lV = 0.0
    sinv = 0.0
    n_tab = 0
    exact = False
    i0 = i1 = 0
    if llo < LOGW:                                   # tabulated part
        lo = math.exp(llo)
        i0 = idx(lo * DN)
        i1 = idx(math.exp(tab_hi) * UP) if tab_hi < LOGW else len(_T["primes"])
        n_tab = i1 - i0
        L += dsum("g", i0, i1)
        Llo += dsum("g", i0, i1, up=False)
        s2 += dsum("g2", i0, i1)
        lV += dsum("lv", i0, i1)
        sinv += dsum("inv", i0, i1)
        exact = (lhi <= LOGW)
    if lhi > LOGW:                                   # analytic part [max(lo,W), hi)
        la = max(llo, LOGW)
        a_m2 = math.exp(min(la, 700.0)) - 2.0
        core = math.log(lhi / la)
        err = 0.5 / (la * la) + 0.5 / (lhi * lhi)
        La_up = (core + err + 1.0 / a_m2) * UP
        L += La_up
        Llo += max(0.0, (core - err) * DN)
        s2 += 1.0 / a_m2 * UP
        lV += La_up + 1.0 / a_m2 * UP
        sinv += La_up
        ln_an = lhi - math.log(lhi) + math.log1p(1.5 / lhi)       # log upper bd of pi(hi)
    V = math.exp(-lV)                                 # lower bound of V(B)
    Vp = V                                            # default: V^+(S) >= V(S) >= V(B)
    if exact and n_tab <= EXACT_MAX:
        n = n_tab
        es = esym_exact(i0, i1, min(J, n)) + [0.0] * max(0, J - n)
        eJ = es[J] * UP
        if a >= 1:
            # monotonicity condition  e_{2a}(B) <= V(B)  =>  V^+_{2a}(S) >= V^+_{2a}(B) for all S
            if es[2 * a] * UP <= V and not NO_VPLUS:
                vp = sum(((-1) ** j) * es[j] for j in range(0, 2 * a + 1))
                vp -= 1e-9 * sum(es[j] for j in range(0, 2 * a + 1))   # float cancellation guard
                Vp = max(V, vp)
        else:
            Vp = 1.0
    else:
        eJ = math.exp(J * math.log(L) - math.lgamma(J + 1)) * UP
        if a >= 1:
            U = [math.exp(j * math.log(L) - math.lgamma(j + 1)) * UP if L > 0 else (1.0 if j == 0 else 0.0)
                 for j in range(0, 2 * a + 1)]
            if U[2 * a] <= V and Llo > 0 and not NO_VPLUS:
                vp = 1.0
                for j in range(1, 2 * a + 1):
                    if j % 2 == 1:
                        vp -= U[j]
                    else:
                        dj = math.exp(j * math.log(Llo) - math.lgamma(j + 1))
                        dj -= s2 * math.exp((j - 2) * math.log(L) - math.lgamma(j - 1)) / 2.0 if j > 2 else s2 / 2.0
                        vp += max(0.0, dj) * DN
                Vp = max(V, vp)
        else:
            Vp = 1.0
    if exact:
        n = n_tab
        ls = [log_binom(n, j) for j in range(0, min(2 * a, n) + 1)]
        lcnt = logsumexp(ls) + 1e-9
        lodd = log_binom(n, J) + 1e-9 if J <= n else -math.inf
        Lam = dsum("ell", i0, i1)
        if n > 0 and a > 0:
            num = logsumexp([log_binom(n - 1, j - 1) for j in range(1, min(2 * a, n) + 1)])
            lbar = Lam * math.exp(num - lcnt + 2e-9)
        else:
            lbar = 0.0
        lbar_odd = Lam * J / n * UP if n > 0 else 0.0
    else:
        ln = logsumexp([ln_an, math.log(n_tab)]) if n_tab > 0 else ln_an
        ls = [j * ln - math.lgamma(j + 1) for j in range(0, 2 * a + 1)]
        lcnt = logsumexp(ls) + 1e-9
        lodd = J * ln - math.lgamma(J + 1) + 1e-9
        lbar = 2 * a * lhi
        lbar_odd = J * lhi
    return dict(eJ=eJ, lV=lV, lVp=-math.log(Vp), lcnt=lcnt, lodd=lodd, lbar=lbar, lbar_odd=lbar_odd,
                sinv=sinv, L=L)


def top_data(lz1, ly, Q2):
    """bounds for the weighted block [z1, y), w(q) = 1 - log q/log y.
    returns A1 (upper bd of sum w(q) q/(q-1)^2), lC1 (log upper bd of sum w(q)),
    lWL1 (log upper bd of sum w(q) log q), C2, WL2 (same for squares q<=Q2, log q^2),
    triv (upper bd of sum over (q,j) not in G of w(q)/q^j)."""
    A1 = 0.0
    lC = []
    lWL = []
    C2 = 0.0
    WL2 = 0.0
    triv = 0.0
    if lz1 < LOGW:
        z1 = math.exp(lz1)
        i0 = idx(z1 * DN)
        if ly < LOGW:
            i1 = idx(math.exp(ly) * UP)
        else:
            i1 = len(_T["primes"])
        # w(q) = 1 - log q / ly ; subtracted parts need lower bounds
        A1 += dsum("a", i0, i1) - dsum("al", i0, i1, up=False) / ly
        c1 = (i1 - i0) - dsum("lg", i0, i1, up=False) / ly
        wl1 = dsum("lg", i0, i1) - dsum("lg2", i0, i1, up=False) / ly
        if c1 > 0:
            lC.append(math.log(c1 * UP))
        if wl1 > 0:
            lWL.append(math.log(wl1 * UP))
        q2 = min(float(Q2) + 0.5, math.exp(ly) * UP if ly < LOGW else float(WLIM))
        i2 = max(i0, min(idx(q2), i1))
        C2 = max(0.0, (i2 - i0) - dsum("lg", i0, i2, up=False) / ly) * UP
        WL2 = 2.0 * max(0.0, dsum("lg", i0, i2) - dsum("lg2", i0, i2, up=False) / ly) * UP
        triv += dsum("cu", i0, i2)                                   # j>=3, q<=Q2 (w<=1)
        triv += max(0.0, dsum("sq", i2, i1) - dsum("sql", i2, i1, up=False) / ly)  # j>=2, Q2<q<min(y,W)
        if ly > LOGW:
            triv += 1.0 / (WLIM - 1.0)                               # j>=2, q>=W
    else:
        triv += 1.0 / (math.exp(min(lz1, 700.0)) - 1.0)
    if ly > LOGW:
        la = max(lz1, LOGW)
        wa = 1.0 - la / ly
        a_m1 = math.exp(min(la, 700.0)) - 1.0
        A1 += ((math.log(ly / la) - 1.0 + la / ly) + wa / (la * la) + 3.0 / a_m1) * UP
        # log of (1/ly) * [ y/ly + 2.5 y/ly^2 + 40 y/ly^3 + 5 sqrt(y)/la^3 ]
        t = 1.0 / ly + 2.5 / ly ** 2 + 40.0 / ly ** 3
        t2 = -0.5 * ly - 3 * math.log(la) + math.log(5.0)
        lc_an = ly - math.log(ly) + logsumexp([math.log(t), t2]) + 1e-9
        lC.append(lc_an)
        lWL.append(lc_an + math.log(ly))
    lC1 = logsumexp(lC) if lC else -math.inf
    lWL1 = logsumexp(lWL) if lWL else -math.inf
    return dict(A1=A1, lC1=lC1, lWL1=lWL1, C2=C2, WL2=WL2, triv=triv)


def check_cell(k, La, Lb, ly, Q2, blocks, verbose=False):
    """returns (ok, log LHS, log RHS, info).  Inequality (I) of THEOREM.md, divided by N."""
    build_tables()
    info = {}
    if not (La <= Lb and La >= 42.8):
        return False, 0.0, 1.0, {"err": "range"}
    lam = (k + 1) - Lb / ly * UP
    if lam <= 0:
        return False, 0.0, 1.0, {"err": "lambda<=0"}
    lz1 = blocks[0][0]
    if not (math.log(3.0) < lz1 < ly):
        return False, 0.0, 1.0, {"err": "z1"}
    # structural checks on blocks: contiguous, ending at log 3
    prev = lz1
    for (lhi, llo, a) in blocks:
        if lhi != prev or not (llo < lhi) or a < 0 or int(a) != a:
            return False, 0.0, 1.0, {"err": "blocks"}
        prev = llo
    if prev > math.log(3.0):
        return False, 0.0, 1.0, {"err": "blocks do not reach 3"}
    td = top_data(lz1, ly, Q2)
    eta = td["A1"] / lam
    lVrest = 0.0
    lT0 = 0.0
    sinv = 0.0
    lbar_sum = 0.0
    bds = []
    for (lhi, llo, a) in blocks:
        bd = block_data(lhi, llo, a)
        bds.append(bd)
        # loss term e_{2a+1}(B_i)/Vlb_i  where V^+_{i,S} >= Vlb_i for every subset S (Vlb_i = 1 if a = 0)
        eta += bd["eJ"] * math.exp(bd["lVp"])
        lVrest += bd["lVp"]
        lT0 += bd["lcnt"]
        sinv += bd["sinv"]
        lbar_sum += bd["lbar"]
    bracket = 1.0 - eta * UP
    info.update(lam=lam, eta=eta, lVrest=-lVrest, lT0=lT0, bracket=bracket)
    # Li(N)/N >= 1/L + 1/L^2 - 3/N >= 1/Lb + 1/Lb^2 - 3 exp(-La) on the cell
    LiN = (1.0 / Lb + 1.0 / Lb ** 2 - 3.0 * math.exp(-La)) * DN
    B = td["triv"] * math.exp(sinv) / lam * UP
    LHS = math.exp(-lVrest) * DN * bracket * LiN - B
    # remainder: sum |coef| (c0 + c1 * ell(modulus))
    c0 = La / (8 * math.pi) + 1 / (4 * math.pi) + 6.0 / La
    c1 = 1 / (2 * math.pi) + 3.0 / La
    # D-part: T_D = T0 * (1 + sum odd_i/cnt_i);  W_D <= T0*lbar_sum + sum_i T0*(odd_i/cnt_i)*(lbar_sum + lbar_odd_i)
    terms = [lT0 + math.log(c0 + c1 * lbar_sum)]
    for bd in bds:
        if bd["lodd"] > -math.inf:
            terms.append(lT0 + bd["lodd"] - bd["lcnt"] + math.log(c0 + c1 * (lbar_sum + bd["lbar_odd"])))
    # top part: (1/lam) * [ (C1 + C2) * T0 * (c0 + c1*lbar_sum) + c1 * (WL1 + WL2) * T0 ]
    lCtot = logsumexp([td["lC1"], math.log(td["C2"]) if td["C2"] > 0 else -math.inf])
    lWtot = logsumexp([td["lWL1"], math.log(td["WL2"]) if td["WL2"] > 0 else -math.inf])
    if lCtot > -math.inf:
        terms.append(lT0 + lCtot - math.log(lam) + math.log(c0 + c1 * lbar_sum))
    if lWtot > -math.inf:
        terms.append(lT0 + lWtot - math.log(lam) + math.log(c1))
    lR = logsumexp(terms) - 0.5 * La
    lRHS = logsumexp([lR, math.log(La / math.log(2.0) + 1.0) - La]) + 2e-9
    info.update(B=B, lR=lR, lRHS=lRHS, LiN=LiN, lCtot=lCtot, lmain=-lVrest - math.log(Lb))
    if not (bracket > 0 and LHS > 0):
        info["lLHS"] = -math.inf
        return False, LHS, lRHS, info
    lLHS = math.log(LHS)
    info["lLHS"] = lLHS
    ok = lLHS > lRHS + 1e-3          # relative margin >= 1e-3 required
    return ok, lLHS, lRHS, info


if __name__ == "__main__":
    build_tables()
    print("tables built:", len(_T["primes"]), "odd primes <", WLIM)
