#!/usr/bin/env python3
"""
V2 empirical tests (a),(b): Propositions 1, 2, 3, inequality (4.1) and expansion (5.1) of THEOREM.md
on real data, for small even N and toy (legal) sieve parameters.  Independent of A5's code.

For every prime p <= N the weight X(N-p) is computed POINTWISE from the definition before
Proposition 1 (x_i, y_i as explicit alternating binomial sums; x_top from valuations).
Checks per (N, config):
  P1   X(n) <= 1[good(n)]                                   for all n = N-p
  P2   p !| N, n != 1, good(n)  =>  n >= 2 and Omega(n) <= k
  4.1  #{p !| N : N-p >= 2, Omega(N-p) <= k} >= sum X - omega(N) - 1
  5.1  sum_p X_G(N-p) == sum_{d in D} mu(d) pi(N;d,N) - (1/lam) sum_{(q,j) in G} w(q) sum_{d in D0} mu(d) pi(N;q^j d,N)
       (explicit enumeration of all moduli; also Lemma A termwise on these moduli)
  b1   true main term  M_true(N) >= Li(N) Vlb (1-eta)        (when eta < 1)
  b2   |sum X_G - M_true| <= sqrt(N) [c0 T + c1 W]
  b3   non-G part >= -N B
  b4   sum X >= Li(N) Vlb (1-eta) - N B - sqrt(N)[c0 T + c1 W]      (5.2)
usage: python emp_ab.py        (about 1-2 min; writes emp_ab.log)
"""
import math, sys, time, os, itertools
from math import comb

EULER = 0.5772156649015329
LI2 = 1.0451637801174928


def Li(x):
    lx = math.log(x)
    s = 0.0
    t = 1.0
    for k in range(1, 400):
        t *= lx / k
        s += t / k
        if t / k < 1e-18 * s:
            break
    return EULER + math.log(lx) + s - LI2


def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b'\x00\x00'
    i = 2
    while i * i <= n:
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
        i += 1
    return s


INC = bytes((i + 1) & 255 for i in range(256))


def omega_table(n, sv):
    """Omega(m) for 0 <= m <= n via translate trick"""
    om = bytearray(n + 1)
    for q in range(2, n + 1):
        if sv[q]:
            pp = q
            while pp <= n:
                om[pp::pp] = om[pp::pp].translate(INC)
                pp *= q
    return om


def alt(m, J):
    """sum_{j<=J} (-1)^j C(m,j)  (explicit)"""
    return sum((-1) ** j * comb(m, j) for j in range(0, J + 1))


def esym(gs, J):
    e = [0.0] * (J + 1)
    e[0] = 1.0
    for t, g in enumerate(gs):
        for j in range(min(J, t + 1), 0, -1):
            e[j] += e[j - 1] * g
    return e


def phi_sqfree_times(q, j, dprimes):
    r = (q - 1) * q ** (j - 1) if q else 1
    for x in dprimes:
        r *= (x - 1)
    return r


def ell_mod(q, j, dprimes):
    """ell(m) = log m - sum_{p|m} log p/(p-1)"""
    v = 0.0
    if q:
        v += j * math.log(q) - math.log(q) / (q - 1)
    for x in dprimes:
        v += math.log(x) * (x - 2) / (x - 1)
    return v


def run(N, cfg, SV, OM, PR, log):
    name, k, blocks, ufrac, Q2, nbfac = cfg
    t0 = time.time()
    L = math.log(N)
    Nb = N * nbfac
    y = math.exp(L / ufrac)
    z1 = blocks[0][0]
    lam = k + 1 - math.log(Nb) / math.log(y)
    if not (3 < z1 < y and lam > 0):
        log('%-5s N=%-9d skipped (illegal toy parameters: z1=%g, y=%.1f, lam=%.3f)' % (name, N, z1, y, lam))
        return None
    sv = SV
    ly = math.log(y)
    def w(q):
        return 1.0 - math.log(q) / ly
    Bs = [[q for q in PR if lo <= q < hi and q % 2 == 1] for (hi, lo, a) in blocks]
    allsmall = [q for q in PR if 3 <= q < z1]
    assert sorted(sum(Bs, [])) == allsmall, 'blocks do not partition odd primes < z1'
    As = [a for (_, _, a) in blocks]
    Ss = [[q for q in B if N % q] for B in Bs]
    Q0 = [q for q in PR if z1 <= q < y]
    Q = [q for q in Q0 if N % q]
    r = len(blocks)
    inG = lambda q, j: j == 1 or (j == 2 and q <= Q2)
    # ---- per-prime records
    rec = {}
    def hit_positions(mod):
        res = N % mod
        sl = sv[res:N + 1:mod]
        t = sl.find(1)
        while t != -1:
            yield res + t * mod
            t = sl.find(1, t + 1)
    for bi, S in enumerate(Ss):
        for q in S:
            for p in hit_positions(q):
                rc = rec.get(p)
                if rc is None:
                    rc = rec[p] = [0] * r + [0.0, 0.0]
                rc[bi] += 1
    for q in Q:
        wq = w(q)
        j = 1
        pp = q
        while pp <= N:
            for p in hit_positions(pp):
                rc = rec.get(p)
                if rc is None:
                    rc = rec[p] = [0] * r + [0.0, 0.0]
                rc[r + (0 if inG(q, j) else 1)] += wq
            j += 1
            pp *= q
    # ---- pointwise loop over all primes p <= N
    piN = 0
    SX = SXG = SnonG = 0.0
    n_good = 0
    cnt = 0
    viol1 = viol2 = 0
    maxX = -1e9
    p = sv.find(1)
    while p != -1:
        piN += 1
        n = N - p
        rc = rec.get(p)
        if rc is None:
            X = XG = 1.0
            nonG = 0.0
            good = True
        else:
            ys = [alt(rc[i], 2 * As[i]) for i in range(r)]
            xs = [alt(rc[i], 2 * As[i] + 1) for i in range(r)]
            yprod = 1
            for v in ys:
                yprod *= v
            corr = 0
            for i in range(r):
                if ys[i] != xs[i]:
                    pr_ = 1
                    for j2 in range(r):
                        if j2 != i:
                            pr_ *= ys[j2]
                    corr += (ys[i] - xs[i]) * pr_
            xtop = 1.0 - (rc[r] + rc[r + 1]) / lam
            X = xtop * yprod - corr
            XG = (1.0 - rc[r] / lam) * yprod - corr
            nonG = -(rc[r + 1] / lam) * yprod
            good = all(rc[i] == 0 for i in range(r)) and xtop > 0
        if X > (1.0 if good else 0.0) + 1e-9:
            viol1 += 1
        maxX = max(maxX, X)
        SX += X
        SXG += XG
        SnonG += nonG
        if good:
            n_good += 1
        pdivN = (N % p == 0)
        if (not pdivN) and n != 1 and good:
            if not (n >= 2 and OM[n] <= k):
                viol2 += 1
        if (not pdivN) and n >= 2 and OM[n] <= k:
            cnt += 1
        p = sv.find(1, p + 1, N + 1)
    # exact omega(N)
    nn = N
    omegaN = 0
    for q in PR:
        if q * q > nn:
            break
        if nn % q == 0:
            omegaN += 1
            while nn % q == 0:
                nn //= q
    if nn > 1:
        omegaN += 1
    ok41 = cnt >= SX - omegaN - 1 - 1e-6
    # ---- (b) uniform quantities (with B_i, Q0)
    LiN = Li(N)
    c0 = L / (8 * math.pi) + 1 / (4 * math.pi) + 6 / L
    c1 = 1 / (2 * math.pi) + 3 / L
    Vlb = 1.0
    eta = sum(w(q) * q / (q - 1.0) ** 2 for q in Q0) / lam
    cnts = []; odds = []; Us = []; Uodds = []
    for B, a in zip(Bs, As):
        gs = [1.0 / (q - 1) for q in B]
        e = esym(gs, 2 * a + 1)
        Vb = math.prod(1 - g for g in gs)
        if a == 0:
            vlb = 1.0
        else:
            vplus = sum((-1) ** j * e[j] for j in range(2 * a + 1))
            vlb = max(Vb, vplus) if e[2 * a] <= Vb else Vb
        eta += e[2 * a + 1] / vlb
        Vlb *= vlb
        n = len(B)
        ell = sum(math.log(q) * (q - 2) / (q - 1) for q in B)
        cnts.append(sum(comb(n, j) for j in range(2 * a + 1)))
        odds.append(comb(n, 2 * a + 1))
        Us.append(ell * sum(comb(n - 1, j - 1) for j in range(1, 2 * a + 1)) if n else 0.0)
        Uodds.append(ell * comb(n - 1, 2 * a) if n else 0.0)
    T0 = math.prod(cnts)
    Dstar = T0 + sum(odds[i] * T0 // cnts[i] for i in range(r))
    W0 = sum(Us[i] * T0 / cnts[i] for i in range(r))
    SellD = 0.0
    for i in range(r):
        SellD += Uodds[i] * T0 / cnts[i]
        for j in range(r):
            if j != i:
                SellD += odds[i] * Us[j] * T0 / (cnts[i] * cnts[j])
    C1 = sum(w(q) for q in Q0); WL1 = sum(w(q) * math.log(q) for q in Q0)
    C2 = sum(w(q) for q in Q0 if q <= Q2); WL2 = 2 * sum(w(q) * math.log(q) for q in Q0 if q <= Q2)
    calT = Dstar + (C1 + C2) * T0 / lam
    calW = W0 + SellD + ((C1 + C2) * W0 + (WL1 + WL2) * T0) / lam
    Triv = sum(w(q) / (q * q * (q - 1.0)) if q <= Q2 else w(q) / (q * (q - 1.0)) for q in Q0)
    Bq = math.exp(sum(1.0 / q for q in allsmall)) * Triv / lam
    rem_bound = math.sqrt(N) * (c0 * calT + c1 * calW)
    main_lb = LiN * Vlb * (1 - eta)
    bound = main_lb - N * Bq - rem_bound
    # ---- true main term for this N (with S_i, Q)
    Vp = 1.0
    lossS = 0.0
    for S, a in zip(Ss, As):
        gs = [1.0 / (q - 1) for q in S]
        e = esym(gs, 2 * a + 1)
        vplus = sum((-1) ** j * e[j] for j in range(2 * a + 1))
        Vp *= vplus
        lossS += e[2 * a + 1] / vplus
    topS = sum(w(q) * (1.0 / (q - 1) + (1.0 / (q * (q - 1.0)) if q <= Q2 else 0.0)) for q in Q)
    M_true = LiN * Vp * (1 - lossS - topS / lam)
    R_true = SXG - M_true
    # ---- explicit enumeration of moduli: identity (5.1) and Lemma A termwise
    enum_done = False
    idn_err = float('nan'); maxratio = float('nan'); nmod = 0; M_enum = float('nan')
    D0size = 1
    for S, a in zip(Ss, As):
        D0size *= sum(comb(len(S), j) for j in range(2 * a + 1))
    if D0size <= 3000:
        enum_done = True
        def divs(S, lo, hi):
            for j in range(lo, hi + 1):
                for c in itertools.combinations(S, j):
                    yield c
        D0 = [()]
        for S, a in zip(Ss, As):
            D0 = [d + c for d in D0 for c in divs(S, 0, 2 * a)]
        Di = []
        for i in range(r):
            cur = [()]
            for i2, (S, a) in enumerate(zip(Ss, As)):
                if i2 == i:
                    cur = [d + c for d in cur for c in divs(S, 2 * a + 1, 2 * a + 1)]
                else:
                    cur = [d + c for d in cur for c in divs(S, 0, 2 * a)]
            Di += cur
        def pimod(m):
            if m > N:
                return 0
            return sum(sv[N % m:N + 1:m]) if m > 1 else piN
        tot = 0.0
        M_enum = 0.0
        maxratio = 0.0
        sqN = math.sqrt(N)
        def one(coef, q, j, d):
            nonlocal tot, M_enum, maxratio, nmod
            m = (q ** j if q else 1) * math.prod(d)
            pm = pimod(m)
            ph = phi_sqfree_times(q, j, d)
            E = sqN * (c1 * ell_mod(q, j, d) + c0)
            ratio = abs(pm - LiN / ph) / E
            maxratio = max(maxratio, ratio)
            tot += coef * pm
            M_enum += coef * LiN / ph
            nmod += 1
        for d in D0 + Di:
            one((-1) ** len(d), 0, 0, d)
        for q in Q:
            wq = w(q)
            for j in (1, 2):
                if inG(q, j):
                    for d in D0:
                        one(-(wq / lam) * (-1) ** len(d), q, j, d)
        idn_err = abs(tot - SXG)
    res = dict(name=name, N=N, k=k, lam=lam, y=y, piN=piN, SX=SX, n_good=n_good, cnt=cnt, omegaN=omegaN,
               viol1=viol1, viol2=viol2, ok41=ok41, maxX=maxX, eta=eta, Vlb=Vlb, main_lb=main_lb,
               M_true=M_true, M_enum=M_enum, R_true=R_true, rem_bound=rem_bound, SnonG=SnonG, NB=N * Bq,
               bound=bound, idn_err=idn_err, maxratio=maxratio, nmod=nmod, enum=enum_done, T=calT, W=calW)
    chk = []
    chk.append(('P1', viol1 == 0))
    chk.append(('P2', viol2 == 0))
    chk.append(('SX<=good', SX <= n_good + 1e-6))
    chk.append(('4.1', ok41))
    if enum_done:
        chk.append(('5.1', idn_err < 1e-6 * max(1.0, abs(SXG))))
        chk.append(('LemA', maxratio <= 1.0))
        chk.append(('Menum', abs(M_enum - M_true) < 1e-7 * max(1.0, abs(M_true))))
    if eta < 1:
        chk.append(('b1', M_true >= main_lb - 1e-9 * abs(main_lb)))
        chk.append(('b4', SX >= bound))
    chk.append(('b2', abs(R_true) <= rem_bound))
    chk.append(('b3', SnonG >= -N * Bq - 1e-9))
    res['checks'] = chk
    res['allok'] = all(c[1] for c in chk)
    log('%-5s N=%-9d k=%d lam=%.3f y=%8.1f pi(N)=%-7d | sumX=%12.3f  #good=%-7d  #(Om<=k)=%-7d omega(N)=%d maxX=%.3f | eta=%.4f Vlb=%.4f main_lb=%11.2f M_true=%11.2f%s | R_true=%10.2f rem_bd=%.3e (|R|/bd=%.2e) | nonG=%9.3f >= -NB=%10.2f | (5.2) bound=%.4e | moduli=%d idn_err=%.1e LemA maxratio=%.4f | %s  [%.1fs]'
        % (name, N, k, lam, y, piN, SX, n_good, cnt, omegaN, maxX, eta, Vlb, main_lb, M_true,
           (' (enum %.2f)' % M_enum) if enum_done else '', R_true, rem_bound, abs(R_true) / rem_bound, SnonG, -N * Bq, bound,
           nmod, idn_err, maxratio, ' '.join('%s:%s' % (a, 'ok' if b else 'FAIL') for a, b in chk), time.time() - t0))
    return res


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    out = open(os.path.join(here, 'emp_ab.log'), 'w')
    def log(s):
        print(s)
        out.write(s + '\n')
        out.flush()
    NMAX = 10 ** 7 + 100
    t0 = time.time()
    SV = sieve(NMAX)
    PR = [i for i in range(2, 200000) if SV[i]]   # must exceed max y = N^(2/3) = 46416 (first run used 20000: test bug, see report)
    OM = omega_table(NMAX, SV)
    log('sieve + Omega table to %d: %.1fs' % (NMAX, time.time() - t0))
    # configs: (name, k, blocks [(hi, lo, a)] from z1 down to 3, u (y = N^(1/u)), Q2, N_b/N)
    cfgs = [
        ('cfgA', 4, [(24, 11, 0), (11, 3, 1)], 3.6, 40, 1),
        ('cfgB', 3, [(60, 30, 0), (30, 8, 1), (8, 3, 1)], 2.6, 0, 1),
        ('cfgC', 2, [(14, 3, 0)], 1.5, 100, 1),
        ('cfgD', 2, [(100, 50, 1), (50, 20, 1), (20, 3, 2)], 2.2, 150, 1),
        ('cfgE', 4, [(24, 11, 0), (11, 3, 4)], 3.75, 30, 1.5),       # first-cell-like: exact sieve by 3,5,7
        ('cfgF', 3, [(40, 12, 1), (12, 3, 0)], 2.9, 10 ** 9, 2),     # all squares in G, N_b = 2N
    ]
    Ns = [10 ** 4, 10002, 10008, 30030, 65536, 99998, 10 ** 5, 510510, 10 ** 6, 1000002, 1000004,
          1048576, 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19, 9999998, 10 ** 7]
    allres = []
    for N in Ns:
        sv = SV[:N + 1]
        for cfg in cfgs:
            rr = run(N, cfg, sv, OM, PR, log)
            if rr is not None:
                allres.append(rr)
    nfail = sum(1 for r in allres if not r['allok'])
    log('')
    log('runs: %d ; runs with any failed check: %d' % (len(allres), nfail))
    for key in ('P1', 'P2', 'SX<=good', '4.1', '5.1', 'LemA', 'Menum', 'b1', 'b2', 'b3', 'b4'):
        tot = sum(1 for r in allres for c in r['checks'] if c[0] == key)
        okc = sum(1 for r in allres for c in r['checks'] if c[0] == key and c[1])
        log('  check %-9s: %d / %d ok' % (key, okc, tot))
    log('max over runs of |R_true|/rem_bound = %.3e ; max LemA ratio = %.4f ; min (M_true/main_lb) over eta<1 runs = %.4f ; max sumX/#good = %.4f'
        % (max(abs(r['R_true']) / r['rem_bound'] for r in allres),
           max(r['maxratio'] for r in allres if r['enum']),
           min(r['M_true'] / r['main_lb'] for r in allres if r['eta'] < 1 and r['main_lb'] > 0),
           max(r['SX'] / r['n_good'] for r in allres)))
    log('total %.1fs' % (time.time() - t0))
    return 0 if nfail == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
