# -*- coding: utf-8 -*-
"""tail.py -- verifies the tail inequality (T) of THEOREM.md, section 7:
for every even N with log N >= L3 the weighted block-Bonferroni sieve with the fixed
"scale-invariant" parameters below has a positive lower bound.  The script evaluates the
uniform bounds (T1)-(T10) at L = L3 and checks the monotonicity side conditions; the
argument that this suffices for all L >= L3 is in THEOREM.md.
usage: python tail.py [k]     (k = 4 default, k = 5 also supported)"""
import math, sys
import wsieve as ws

UP = 1.0 + 1e-9
DN = 1.0 - 1e-9

def fact(n):
    return float(math.factorial(n))

def run(k=4, verbose=True):
    ws.build_tables()
    T = ws._T
    W = ws.WLIM
    LOGW = ws.LOGW
    L3 = 1.0e5
    u, v = 3.5, 25.0
    c1, c2, c3 = 2.3, 2.9, 3.8
    theta = 5.66                      # exp(5.66) = 287.1... >= 286
    assert math.exp(theta) >= 286.5
    lam = k + 1 - u
    assert lam >= 1.0
    zeta3 = L3 / v                    # log z1 at L = L3
    assert zeta3 >= LOGW and zeta3 / (c1 * c2) >= LOGW
    out = {}
    # ---- (T1) top block
    I = math.log(v / u) - 1.0 + u / v
    eps_top = (1.0 - u / v) / zeta3 ** 2 + 3.0 / (math.exp(min(zeta3, 700.0)) - 1.0)
    loss_top = (I + eps_top) * UP / lam
    # ---- (T2) blocks 1, 2 (a = 1, 2): boundaries beta_0=zeta, beta_1=zeta/c1, beta_2=beta_1/c2
    def loss_block(a, c, beta_lo, beta_hi):
        eps = 0.5 / beta_lo ** 2 + 0.5 / beta_hi ** 2
        tiny = 1.0 / (math.exp(min(beta_lo, 700.0)) - 2.0)
        Lhi = (math.log(c) + eps + tiny) * UP
        Llo = (math.log(c) - eps) * DN
        s2 = tiny * UP
        V = math.exp(-(Lhi + s2)) * DN                   # lower bound of V(B)
        J = 2 * a + 1
        eJ = Lhi ** J / fact(J) * UP
        Uj = [Lhi ** j / fact(j) * UP for j in range(0, 2 * a + 1)]
        Vp = V
        cond = Uj[2 * a] <= V
        if cond and not ws.NO_VPLUS:
            vp = 1.0
            for j in range(1, 2 * a + 1):
                if j % 2 == 1:
                    vp -= Uj[j]
                else:
                    dj = Llo ** j / fact(j) - s2 * Lhi ** (j - 2) / (2.0 * fact(j - 2))
                    vp += max(0.0, dj) * DN
            Vp = max(V, vp)
        return eJ / Vp, cond, Lhi, Vp
    b0, b1, b2 = zeta3, zeta3 / c1, zeta3 / (c1 * c2)
    l1, cond1, L1hi, Vp1 = loss_block(1, c1, b1, b0)
    l2, cond2, L2hi, Vp2 = loss_block(2, c2, b2, b1)
    # ---- (T3) blocks i >= 3 (a_i = i), lower boundary >= exp(theta)
    etiny = 1.0 / (math.exp(theta) - 2.0)
    Lbar = (math.log(c3) + 0.5 / theta ** 2 * (1.0 + 1.0 / c3 ** 2) + etiny) * UP
    def t(i):
        J = 2 * i + 1
        return Lbar ** J / fact(J) * math.exp(Lbar + etiny) * UP
    r = Lbar ** 2 / (12.0 * 13.0)
    assert r < 1
    S3 = t(3) + t(4) + t(5) / (1.0 - r)
    # ---- (T4) final block [3, exp(beta_m)),  beta_m < c3*theta,  a_F = m+3 >= 8
    bF = c3 * theta
    assert bF > LOGW
    nP = len(T["primes"])
    g_tab = ws.dsum("g", 0, nP)
    lv_tab = ws.dsum("lv", 0, nP)
    an = (math.log(bF / LOGW) + 0.5 / LOGW ** 2 + 0.5 / bF ** 2 + 1.0 / (W - 2.0)) * UP
    LF = g_tab + an
    lVF = lv_tab + an + 1.0 / (W - 2.0)
    # m >= 5 at L3 (and m is nondecreasing in L): check beta_5(L3) >= theta
    beta5 = zeta3 / (c1 * c2 * c3 ** 3)
    assert beta5 >= theta, beta5
    JF = 2 * (5 + 3) + 1                                  # = 17; larger J only decreases LF^J/J! (J > LF)
    assert JF > LF
    loss_F = LF ** JF / fact(JF) * math.exp(lVF) * UP
    eta = loss_top + l1 + l2 + S3 + loss_F
    bracket = 1.0 - eta * UP
    # ---- (T6),(T7) main term / N >= Vlb * bracket / L,  Vlb >= (LOGW/zeta) exp(-lv_tab - kappa)
    kappa = 0.5 / LOGW ** 2 + 0.5 / zeta3 ** 2 + 2.0 / (W - 2.0)
    CV = LOGW * math.exp(-lv_tab - kappa) * DN            # V(z1) >= CV / zeta = CV * v / L
    mainL2 = CV * v * bracket                             # (main/N) * L^2 >= mainL2
    # ---- (T8) trivial part  B <= (1/lam) * (zeta/LOGW) e^{g_tab+kappa} / (e^zeta - 1)
    lB = math.log(zeta3 / LOGW) + g_tab + kappa - math.log(lam) - zeta3 + 1e-6
    # ---- (T9) remainder
    # rho'_inf = sum_{i>=1} 2 i / Pi_{i-1},  Pi_0 = 1, Pi_1 = c1, Pi_i = c1 c2 c3^{i-2} (i >= 2)
    rho = 2.0 + 4.0 / c1
    Pi = c1 * c2
    i = 3
    while i < 200:
        rho += 2.0 * i / Pi
        Pi *= c3
        i += 1
    rho *= UP
    deltaE = 0.5 - 1.0 / u - rho / v
    mbar = 2.0 + math.log(L3 / v / (theta * c1 * c2)) / math.log(c3)
    ellmax = L3 * (1.0 / u + (rho + 1.0) / v) + 2.0 * (mbar + 3.0) * c3 * theta
    lRem = math.log(0.2 * L3 + 4.0) + math.log(2.0 + 1.0 / lam) - deltaE * L3 + 2.0 * (mbar + 3.0) * c3 * theta
    lsmall = math.log(L3 / math.log(2.0) + 1.0) - L3
    lRHS = ws.logsumexp([lRem + 2 * math.log(L3), lsmall + 2 * math.log(L3), lB + 2 * math.log(L3)])
    # monotonicity side conditions (THEOREM.md 7.4)
    slope = (3.0 + 2.0 * c3 * theta / math.log(c3)) / L3 - deltaE
    ok = (bracket > 0 and cond1 and cond2 and deltaE > 0 and ellmax <= L3 and slope < 0
          and math.log(mainL2) > lRHS + 1e-3 and L3 > 3 * v)
    out.update(k=k, L3=L3, u=u, v=v, c=(c1, c2, c3), theta=theta, lam=lam, loss_top=loss_top, loss1=l1, loss2=l2,
               S3=S3, loss_F=loss_F, eta=eta, bracket=bracket, CV=CV, mainL2=mainL2, rho=rho, deltaE=deltaE,
               mbar=mbar, ellmax_over_L=ellmax / L3, lRem=lRem, lRHS_L2=lRHS, log_mainL2=math.log(mainL2),
               slope=slope, LF=LF, lVF=lVF, Lbar=Lbar, ok=ok)
    if verbose:
        for kk, vv in out.items():
            print("  %-14s %r" % (kk, vv))
        print("TAIL (k=%d, all log N >= %g):" % (k, L3), "VERIFIED" if ok else "FAILED")
    return ok, out

if __name__ == "__main__":
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    ok, _ = run(k)
    sys.exit(0 if ok else 1)
