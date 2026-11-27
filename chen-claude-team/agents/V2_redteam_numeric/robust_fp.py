#!/usr/bin/env python3
"""
V2: floating-point robustness of A5's double-precision evaluator (a5_wsieve_copy.py = verbatim wsieve.py)
measured against 55-digit decimal arithmetic.
 (1) actual error of every double prefix sum used by A5 (at all block/cell boundary indices) vs its PAD
 (2) cancellation in the alternating sums V^+_{2a}(B) = sum (-1)^j e_j : condition number sum|e_j| / V^+
 (3) lgamma-based log-binomials vs exact integers (pad 1e-9)
 (4) a-priori worst-case rounding bound of each prefix sum vs PAD
 (5) structural statistics of the certificate (side conditions, boundaries vs primes)
usage: python robust_fp.py K   -> robust_fp_k{K}.log
"""
import sys, json, math, os, bisect, time
from decimal import Decimal as D
from math import comb
import a5_wsieve_copy as A
import v2_verify as V2
from v2_verify import I, Table, CN, lnf

k = int(sys.argv[1]) if len(sys.argv) > 1 else 4
here = os.path.dirname(os.path.abspath(__file__))
path = os.path.join(here, '..', 'A5_pk_fullrange', 'cells_k%d.json' % k)
cells = json.load(open(path), parse_float=D)
out = open(os.path.join(here, 'robust_fp_k%d.log' % k), 'w')
def P(*a):
    s = ' '.join(str(x) for x in a)
    print(s); out.write(s + '\n'); out.flush()
A.build_tables()
primes = V2.sieve(V2.W)
assert primes == A._T['primes']
idxs = {}
notes = []
for ci, c in enumerate(cells):
    for bi, (lhi, llo, a) in enumerate(c['blocks']):
        for lb in (lhi, llo):
            if lb not in idxs:
                idxs[lb] = V2.boundary_index(primes, lb, notes, 'cell %d block %d' % (ci, bi))
    if c['ly'] not in idxs:
        idxs[c['ly']] = V2.boundary_index(primes, c['ly'], notes, 'cell %d y' % ci)
need = set(v[0] for v in idxs.values())
for c in cells:
    need.add(bisect.bisect_right(primes, c['Q2']))
# add a regular grid of indices to probe prefix errors more densely
need |= set(range(0, len(primes) + 1, 2000))
tab = Table(primes, need)
T = Table
P('k=%d; %d cells; %d distinct boundary literals; %d snapshot indices' % (k, len(cells), len(idxs), len(tab.snap)))
# ---------------- (1) prefix sums
chan = {'g': T.G, 'g2': T.G2, 'lv': T.LV, 'inv': T.INVQ, 'ell': T.ELL, 'a': T.A, 'al': T.AL, 'lg': T.L, 'lg2': T.L2,
        'sq': T.T2, 'sql': T.T2L, 'cu': T.T3}
P('(1) double prefix sums of A5 vs 55-digit values, over %d indices:' % len(tab.snap))
P('    %-5s %14s %14s %12s %12s %14s' % ('name', 'final value', 'max|err|', 'PAD', 'maxerr/PAD', 'worst-case bd'))
for nm, ch in chan.items():
    mx = 0.0
    for i, snap in tab.snap.items():
        e = abs(float(CN.subtract(D(A._T[nm][i]), snap[ch])))
        mx = max(mx, e)
    final = A._T[nm][len(primes)]
    # a-priori worst case: each of the n additions has error <= ulp(partial)/2 <= 2^-53 * final ; plus term errors (~3 ulp of term)
    wc = len(primes) * 2.0 ** -53 * final + 4 * 2.0 ** -53 * final
    P('    %-5s %14.6f %14.3e %12.1e %12.3e %14.3e %s' % (nm, final, mx, A.PAD[nm], mx / A.PAD[nm], wc, '(worst-case > PAD)' if wc > A.PAD[nm] else ''))
P('    note: A5 uses differences of two prefix values, error <= 2*max|err| + relative 1e-9 inflation.')
# ---------------- (2) cancellation in V+ ; (3) lgamma binomials
maxcond = (0, None); maxcond_noex = (0, None)
worst_lg = (0, None); worst_lg_neg = (0, None)
nex = 0; nbig = 0
minrel = (1e9, None)
minlam = (9, None); maxeta = (0, None); nblk = {}; amax = 0; q2big = 0; q2vals = set()
for ci, c in enumerate(cells):
    lam = float((I(k + 1) - I(c['Lb']) / I(c['ly'])).lo)
    if lam < minlam[0]: minlam = (lam, ci)
    nblk[len(c['blocks'])] = nblk.get(len(c['blocks']), 0) + 1
    if c['Q2'] > V2.W: q2big += 1
    q2vals.add(c['Q2'])
    for bi, (lhi, llo, a) in enumerate(c['blocks']):
        amax = max(amax, a)
        ihi, hiI, _ = idxs[lhi]; ilo, loI, ex3 = idxs[llo]
        if hiI.hi <= V2.W:
            n = ihi - ilo
            # exact binomial sums vs lgamma
            cnt = sum(comb(n, j) for j in range(0, 2 * a + 1))
            lg_exact = lnf(D(cnt))
            lg_a5 = A.logsumexp([A.log_binom(n, j) for j in range(0, min(2 * a, n) + 1)])
            d = lg_a5 - lg_exact
            if abs(d) > abs(worst_lg[0]): worst_lg = (d, (ci, bi, n, a))
            if d < worst_lg_neg[0]: worst_lg_neg = (d, (ci, bi, n, a))
            if n <= 400 and a >= 1:
                nex += 1
                bd = V2.block_data(tab, lhi, llo, a, ihi, ilo, hiI, loI, [])
                cond = float(bd['sum_abs_e'] / bd['Vplus'].lo) if bd['Vplus'].lo > 0 else float('inf')
                if cond > maxcond[0]: maxcond = (cond, (ci, bi, n, a, float(bd['Vplus'].lo), float(bd['V_lo'].lo)))
                # double-precision replica of the alternating sum
                es = A.esym_exact(ilo, ihi, min(2 * a + 1, n)) + [0.0] * max(0, 2 * a + 1 - n)
                vpd = sum(((-1) ** j) * es[j] for j in range(0, 2 * a + 1))
                err = abs(vpd - float(bd['Vplus'].lo))
                guard = 1e-9 * sum(es[j] for j in range(0, 2 * a + 1))
                if err / guard > maxcond_noex[0]: maxcond_noex = (err / guard, (ci, bi, n, a, err, guard))
            elif a >= 1:
                nbig += 1
        # relative distance of boundaries to nearest table prime
        for lb in (lhi, llo):
            idx_, bI, ex = idxs[lb]
            if ex or bI.lo >= V2.W: continue
            for j in (idx_ - 1, idx_):
                if 0 <= j < len(primes):
                    rel = abs(float(bI.lo) - primes[j]) / primes[j]
                    if rel < minrel[0]: minrel = (rel, (ci, bi, float(bI.lo), primes[j]))
P('(2) alternating sums V+_{2a}(B) on exact blocks (n<=400, a>=1): %d blocks; max condition number sum|e_j|/V+ = %.3f at (cell,blk,n,a,V+,V)=%s' % (nex, maxcond[0], maxcond[1]))
P('    max |double V+ - 50-digit V+| / (A5 guard 1e-9*sum e_j) = %.3e at (cell,blk,n,a,err,guard)=%s   (must be < 1)' % maxcond_noex)
P('(3) lgamma log-binomial sums vs exact (table blocks): largest |A5 - exact| = %.3e at (cell,blk,n,a)=%s ; most negative (A5 below exact) = %.3e at %s ; A5 pad = 1e-9'
  % (worst_lg[0], worst_lg[1], worst_lg_neg[0], worst_lg_neg[1]))
P('(5) structure: blocks per cell %s ; max a_i = %d ; min lambda = %.6f at cell %d ; cells with Q2 > W (effective Q2 = W): %d ; distinct Q2 values: %d (max %d)'
  % (sorted(nblk.items()), amax, minlam[0], minlam[1], q2big, len(q2vals), max(q2vals)))
P('    closest approach of a block boundary (other than the exact 3) to a table prime: relative %.3e at (cell,blk,boundary,prime)=%s' % minrel)
lit = cells[0]['blocks'][-1][1]
P('    last-block literal %s - ln 3 = %s  (float(log 3) is ABOVE ln 3, so exp(literal) > 3: read literally the block would miss q=3; the theorem defines b_{r+1}=3 exactly and A5 code uses lo*(1-1e-9))'
  % (lit, CN.subtract(lit, V2.LN3.lo)))
P('    boundary notes from verifier: %s' % (notes if notes else 'none (no ambiguous / near-prime boundaries at relative 1e-9)'))
out.close()
