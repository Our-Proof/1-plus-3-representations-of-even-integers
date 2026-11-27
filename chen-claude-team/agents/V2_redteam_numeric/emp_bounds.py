#!/usr/bin/env python3
"""
V2 extra empirical tests (not requested explicitly, cheap):
 (f) the analytic out-of-table bounds (B1),(B3),(B5),(B7) of THEOREM.md tested against REAL prime sums,
     by pretending the table ends at a' and comparing with exact sums over primes in [a', y), y <= 1e7;
 (g) Lemmas 3 and 4 and (3.1) by brute force over all subsets (exact rational arithmetic);
 (h) uniformity in N of the main-term density for real cells with small blocks: min over ALL subsets
     S_i of B_i (all possible sets of small primes dividing N) of V+(S)[1 - sum e/V+ ] vs Vlb, loss bounds.
usage: python emp_bounds.py  -> emp_bounds.log
"""
import math, random, bisect, json, os, itertools, sys
from fractions import Fraction as F
from math import comb, factorial

here = os.path.dirname(os.path.abspath(__file__))
out = open(os.path.join(here, 'emp_bounds.log'), 'w')
def P(*a):
    s = ' '.join(str(x) for x in a)
    print(s); out.write(s + '\n'); out.flush()

W = 10 ** 7
sv = bytearray([1]) * (W + 1); sv[0:2] = b'\x00\x00'
i = 2
while i * i <= W:
    if sv[i]:
        sv[i * i::i] = bytearray(len(range(i * i, W + 1, i)))
    i += 1
pr = [q for q in range(3, W) if sv[q]]
n = len(pr)
names = ['inv', 'g', 'g2', 'lv', 'a', 'al', 'lg', 'lg2', 'cnt']
acc = {nm: [0.0] * (n + 1) for nm in names}
s = dict.fromkeys(names, 0.0)
for i, q in enumerate(pr):
    lq = math.log(q); g = 1.0 / (q - 1)
    s['inv'] += 1.0 / q; s['g'] += g; s['g2'] += g * g; s['lv'] += -math.log1p(-g)
    t = q / float((q - 1) * (q - 1)); s['a'] += t; s['al'] += t * lq; s['lg'] += lq; s['lg2'] += lq * lq; s['cnt'] += 1
    for nm in names:
        acc[nm][i + 1] = s[nm]
def rs(nm, i0, i1):
    return acc[nm][i1] - acc[nm][i0]

random.seed(20261126)
mins = {}
def upd(key, slack, info):
    if key not in mins or slack < mins[key][0]:
        mins[key] = (slack, info)
NT = 200000
viol = 0
for t in range(NT):
    la = random.uniform(math.log(286.0), math.log(W) - 0.01)
    lb = random.uniform(la + 0.001, math.log(W))
    if t % 4 == 0:
        lb = min(math.log(W), la + random.uniform(0.001, 0.2))     # short intervals too
    a = math.exp(la); b = math.exp(lb)
    i0 = bisect.bisect_left(pr, a); i1 = bisect.bisect_left(pr, b)
    core = math.log(lb / la); eps = 0.5 / la ** 2 + 0.5 / lb ** 2
    S1 = rs('inv', i0, i1); G = rs('g', i0, i1)
    info = (a, b)
    upd('(2.1) lower:  sum 1/q - [log(log b/log a) - eps]', S1 - (core - eps), info)
    upd('(2.1) upper:  [log(log b/log a) + eps] - sum 1/q', core + eps - S1, info)
    upd('(B1) upper:   [core + eps + 1/(a-2)] - sum 1/(q-1)', core + eps + 1 / (a - 2) - G, info)
    upd('(B1) lower:   sum 1/(q-1) - [core - eps]', G - (core - eps), info)
    upd('(B1) s2:      1/(a-2) - sum 1/(q-1)^2', 1 / (a - 2) - rs('g2', i0, i1), info)
    upd('(B3) -logV:   [Lam_up + 1/(a-2)] - (-sum log(1-g))', core + eps + 2 / (a - 2) - rs('lv', i0, i1), info)
    npi = bisect.bisect_left(pr, b) + 1
    upd('(B5) pi(hi):  (hi/log hi)(1+1.5/log hi) - pi(hi)   [relative]', ((b / lb) * (1 + 1.5 / lb) - npi) / npi, info)
    # weighted block [a, y) with y = b
    ly = lb; y = b
    wa = 1 - la / ly
    # exact weighted sums via prefix sums:  sum w(q) f(q) = sum f - (1/ly) sum f log q
    A1 = rs('a', i0, i1) - rs('al', i0, i1) / ly
    C1 = rs('cnt', i0, i1) - rs('lg', i0, i1) / ly
    WL1 = rs('lg', i0, i1) - rs('lg2', i0, i1) / ly
    A1_bd = math.log(ly / la) - 1 + la / ly + wa / la ** 2 + 3 / (a - 1)
    C1_bd = (1 / ly) * (y / ly + 2.5 * y / ly ** 2 + 40 * y / ly ** 3 + 5 * math.sqrt(y) / la ** 3)
    upd('(B7) A1:      bound - sum w(q) q/(q-1)^2', A1_bd - A1, info)
    upd('(B7) C1:      [bound - sum w(q)] / bound', (C1_bd - C1) / C1_bd, info)
    upd('(B7) WL1:     [ly*bound - sum w(q) log q] / (ly*bound)', (ly * C1_bd - WL1) / (ly * C1_bd), info)
P('(f) analytic bounds vs exact prime sums: %d random (a, y) with 286 <= a < y <= 1e7; minimal slack of each bound (negative = violation):' % NT)
for kk, (sl, info) in mins.items():
    P('    %-62s min slack %+.4e   at a=%.1f, b=%.1f %s' % (kk, sl, info[0], info[1], '' if sl >= -1e-10 else '  <<< VIOLATION'))
    if sl < -1e-10: viol += 1
P('    violations: %d' % viol)

# ---------------- (g) Lemma 3, Lemma 4, (3.1) brute force
def esymF(gs, J):
    e = [F(0)] * (J + 1); e[0] = F(1)
    for t, g in enumerate(gs):
        for j in range(min(J, t + 1), 0, -1):
            e[j] += e[j - 1] * g
    return e
small = [q for q in pr if q < 400]
ntest = 0; n_cond = 0; fail3 = 0; fail3u = 0; fail4 = 0; fail31 = 0; n_nocond_viol = 0
for t in range(1500):
    sz = random.randint(1, 10)
    if t % 3 == 0:
        st = random.randint(0, 20); B = small[st:st + sz]          # consecutive primes (as in real blocks)
    else:
        B = sorted(random.sample(small[:40], sz))
    gs = [F(1, q - 1) for q in B]
    a = random.randint(1, 3)
    eB = esymF(gs, 2 * a + 2)
    VB = F(1)
    for g in gs: VB *= (1 - g)
    VpB = sum((-1) ** j * eB[j] for j in range(2 * a + 1))
    Lam = eB[1]; s2 = sum(g * g for g in gs)
    for j in range(0, 2 * a + 3):
        if eB[j] > Lam ** j / factorial(j): fail4 += 1
        if j >= 2 and eB[j] < Lam ** j / factorial(j) - s2 * Lam ** (j - 2) / (2 * factorial(j - 2)): fail4 += 1
    for J in range(0, 2 * a + 2):
        if abs(VB - sum((-1) ** j * eB[j] for j in range(J + 1))) > eB[J + 1]: fail31 += 1
    cond = eB[2 * a] <= VB
    n_cond += cond
    worst = None
    for mask in range(1 << len(B)):
        gS = [gs[i] for i in range(len(B)) if mask >> i & 1]
        eS = esymF(gS, 2 * a)
        VpS = sum((-1) ** j * eS[j] for j in range(2 * a + 1))
        VS = F(1)
        for g in gS: VS *= (1 - g)
        if not (VpS >= VS >= VB > 0): fail3u += 1
        if VpS < VpB:
            if cond: fail3 += 1
            else: worst = True
    if worst: n_nocond_viol += 1
    ntest += 1
P('(g) brute force over all subsets, %d random blocks (<=10 odd primes <400), a in {1,2,3}, exact rationals:' % ntest)
P('    Lemma 3 (cond e_2a(B)<=V(B) => V+(S)>=V+(B) for all S): blocks with cond true %d, failures %d ; unconditional V+(S)>=V(S)>=V(B): failures %d' % (n_cond, fail3, fail3u))
P('    blocks with cond FALSE where some subset has V+(S) < V+(B) (shows the condition matters): %d of %d' % (n_nocond_viol, ntest - n_cond))
P('    Lemma 4 (e_j upper and lower bounds): failures %d ; (3.1) |V - partial sum| <= e_{J+1}: failures %d' % (fail4, fail31))

# ---------------- (h) real cells with small blocks: uniformity over all S
cells = json.load(open(os.path.join(here, '..', 'A5_pk_fullrange', 'cells_k4.json')))
ncell = 0; fails = 0; tight = 1e9
for ci, c in enumerate(cells):
    blocks = c['blocks']
    Bs = []
    for bi, (lhi, llo, a) in enumerate(blocks):
        if lhi >= math.log(40000):
            Bs.append(None)
            continue
        lo = 3.0 if bi == len(blocks) - 1 else math.exp(llo)
        Bs.append([q for q in pr[:5000] if lo <= q < math.exp(lhi)])
    if any(B is None or len(B) > 14 for B in Bs):
        continue
    ncell += 1
    for B, (lhi, llo, a) in zip(Bs, blocks):
        gs = [F(1, q - 1) for q in B]
        eB = esymF(gs, 2 * a + 1)
        VB = F(1)
        for g in gs: VB *= (1 - g)
        VpB = sum((-1) ** j * eB[j] for j in range(2 * a + 1))
        if a == 0: Vlb = F(1)
        elif eB[2 * a] <= VB: Vlb = max(VB, VpB)
        else: Vlb = VB
        loss_bd = eB[2 * a + 1] / Vlb
        for mask in range(1 << len(B)):
            gS = [gs[i] for i in range(len(B)) if mask >> i & 1]
            eS = esymF(gS, 2 * a + 1)
            VpS = sum((-1) ** j * eS[j] for j in range(2 * a + 1))
            if VpS < Vlb or eS[2 * a + 1] / VpS > loss_bd:
                fails += 1
            tight = min(tight, float(VpS / Vlb))
P('(h) real cells of cells_k4.json whose blocks all have <= 14 primes: %d cells; every subset S of every block: V+(S) >= Vlb_i and e_{2a+1}(S)/V+(S) <= e_{2a+1}(B)/Vlb_i : failures %d ; min V+(S)/Vlb_i = %.6f' % (ncell, fails, tight))
out.close()
