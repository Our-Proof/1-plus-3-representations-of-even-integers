"""A8: closer look at the family N = 2^k (flagged by structured.py: one k with U ~ 10.9 among 259).

For 62 <= k <= KMAX: w(2^k), t (sieve-surviving composite anchors below w), U = -t ln(1 - mert/ln N).
Note: for k even, 2^k - q^2 = (2^(k/2)-q)(2^(k/2)+q) is always composite (algebraic factor), so the
anchors m = q^2 are dead for trivial reasons; they are reported separately (t_sq) and excluded in U_adj.
Usage: python pow2.py [KMAX=700]  -> pow2_table.txt
"""
import math, sys
from common import Shield

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 700
sh = Shield(60000)
SQ = {q * q for q in range(3, 250, 2)}
rows = []
for k in range(62, KMAX + 1):
    N = 1 << k
    alive = sh.alive_mask(N)
    t = tsq = 0
    w = None
    while alive:
        b = alive & -alive
        alive ^= b
        m = sh.anc[b.bit_length() - 1]
        n = N - m
        if pow(2, n - 1, n) == 1 and all(pow(a, n - 1, n) == 1 for a in (3, 5, 7)):
            w = m
            break
        t += 1
        if k % 2 == 0 and m in SQ:
            tsq += 1
    lam = -math.log(1 - sh.mert / (k * math.log(2)))
    rows.append((t * lam, (t - tsq) * lam, k, w, t, tsq))
n_gap = sum(1 for r in rows if r[2] <= 320)
out = [f"# N=2^k, k=62..{KMAX} ({len(rows)} values; {n_gap} of them in the gap k<=320).  columns: k w t t_sq U U_adj w/ln^2N",
       f"# mean U (gap) = {sum(r[0] for r in rows if r[2]<=320)/n_gap:.3f}, mean U_adj (gap) = {sum(r[1] for r in rows if r[2]<=320)/n_gap:.3f}; "
       f"mean U (all) = {sum(r[0] for r in rows)/len(rows):.3f}, mean U_adj (all) = {sum(r[1] for r in rows)/len(rows):.3f}",
       f"# counts U>=5: {sum(r[0]>=5 for r in rows)} (model {len(rows)*math.exp(-5):.2f}); U>=8: {sum(r[0]>=8 for r in rows)} (model {len(rows)*math.exp(-8):.3f}); U>=10: {sum(r[0]>=10 for r in rows)} (model {len(rows)*math.exp(-10):.4f})",
       "# top 12 by U:"]
for U, Ua, k, w, t, tsq in sorted(rows, reverse=True)[:12]:
    out.append(f"{k} {w} {t} {tsq} {U:.2f} {Ua:.2f} {w/(k*math.log(2))**2:.4f}")
open("pow2_table.txt", "w").write("\n".join(out) + "\n")
print("\n".join(out))
