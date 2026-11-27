#!/usr/bin/env python3
"""
V2: cell-by-cell comparison of intermediate quantities between A5's evaluator (verbatim copy
a5_wsieve_copy.py, double precision) and the independent interval verifier v2_verify.py.
usage: python compare_a5.py K        -> compare_k{K}.log / compare_k{K}.csv
"""
import sys, json, math, os, bisect, time
from decimal import Decimal as D
import a5_wsieve_copy as A
import v2_verify as V2
from v2_verify import I, Table, lnf, CN

k = int(sys.argv[1]) if len(sys.argv) > 1 else 4
here = os.path.dirname(os.path.abspath(__file__))
path = os.path.join(here, '..', 'A5_pk_fullrange', 'cells_k%d.json' % k)
cellsD = json.load(open(path), parse_float=D)
cellsF = json.load(open(path))
t0 = time.time()
A.build_tables()
primes = V2.sieve(V2.W)
idxs = {}
for ci, c in enumerate(cellsD):
    for lhi, llo, a in c['blocks']:
        for lb in (lhi, llo):
            if lb not in idxs:
                idxs[lb] = V2.boundary_index(primes, lb, [], '')
    if c['ly'] not in idxs:
        idxs[c['ly']] = V2.boundary_index(primes, c['ly'], [], '')
need = set(v[0] for v in idxs.values())
for c in cellsD:
    need.add(bisect.bisect_right(primes, c['Q2']))
tab = Table(primes, need)
print('tables ready %.1fs' % (time.time() - t0))

def lg(x):
    return lnf(x) if x > 0 else float('-inf')

names = ['lam', 'eta', 'A1', 'logVlb', 'logT0', 'logC12', 'logWL12', 'logT', 'logW', 'Triv', 'S1q', 'logB', 'logLHS', 'logRHS', 'margin']
rows = []
blockrows = []
fout = open(os.path.join(here, 'compare_k%d.csv' % k), 'w')
fout.write('idx;class;' + ';'.join('%s_A5;%s_V2' % (n, n) for n in names) + '\n')
for ci, (cd, cf) in enumerate(zip(cellsD, cellsF)):
    blocks = [tuple(b) for b in cf['blocks']]
    ok, lL, lR, info = A.check_cell(cf['k'], cf['La'], cf['Lb'], cf['ly'], cf['Q2'], blocks)
    td = A.top_data(blocks[0][0], cf['ly'], cf['Q2'])
    bdsA = [A.block_data(*b) for b in blocks]
    r = V2.check_cell(tab, cd, k, idxs, want_detail=True)
    d = r['detail']
    lam = info['lam']
    lT0 = info['lT0']
    lbar_sum = sum(b['lbar'] for b in bdsA)
    sinv = sum(b['sinv'] for b in bdsA)
    lCtot = A.logsumexp([td['lC1'], math.log(td['C2']) if td['C2'] > 0 else -math.inf])
    lWtot = A.logsumexp([td['lWL1'], math.log(td['WL2']) if td['WL2'] > 0 else -math.inf])
    # A5's implied T and W (log)
    tT = [lT0] + [lT0 + b['lodd'] - b['lcnt'] for b in bdsA if b['lodd'] > -math.inf]
    if lCtot > -math.inf:
        tT.append(lT0 + lCtot - math.log(lam))
    lTA = A.logsumexp(tT)
    tW = []
    if lbar_sum > 0:
        tW.append(lT0 + math.log(lbar_sum))
    for b in bdsA:
        if b['lodd'] > -math.inf and lbar_sum + b['lbar_odd'] > 0:
            tW.append(lT0 + b['lodd'] - b['lcnt'] + math.log(lbar_sum + b['lbar_odd']))
    if lCtot > -math.inf and lbar_sum > 0:
        tW.append(lT0 + lCtot - math.log(lam) + math.log(lbar_sum))
    if lWtot > -math.inf:
        tW.append(lT0 + lWtot - math.log(lam))
    lWA = A.logsumexp(tW)
    cls = 'tab' if d['iy'] < tab.np or idxs[cd['ly']][1].hi <= V2.W else ('mixed' if idxs[cd['blocks'][0][0]][1].lo < V2.W else 'out')
    a5 = dict(lam=lam, eta=info['eta'], A1=td['A1'], logVlb=info['lVrest'], logT0=lT0, logC12=lCtot, logWL12=lWtot,
              logT=lTA, logW=lWA, Triv=td['triv'], S1q=sinv, logB=math.log(info['B']), logLHS=lL, logRHS=lR, margin=lL - lR)
    v2 = dict(lam=float(d['lam'].lo), eta=float(d['eta'].hi), A1=float(d['A1'].hi), logVlb=lg(d['Vlb'].lo), logT0=lg(d['T0'].hi),
              logC12=lg((d['C1'] + d['C2']).hi), logWL12=lg((d['WL1'] + d['WL2']).hi), logT=lg(d['calT'].hi), logW=r['logWm'],
              Triv=float(d['Triv'].hi), S1q=float(d['S1q'].hi), logB=lg(d['Bq'].hi), logLHS=r['logLHS'], logRHS=r['logRHSm'], margin=r['margin_m'])
    rows.append((ci, cls, a5, v2))
    fout.write('%d;%s;' % (ci, cls) + ';'.join('%.17g;%.17g' % (a5[n], v2[n]) for n in names) + '\n')
    # per-block comparison
    for bi, (bA, bV) in enumerate(zip(bdsA, d['bds'])):
        blockrows.append((ci, bi, bV['kind'], bV['exact'], bV['vcase'], blocks[bi][2],
                          bA['eJ'], float(bV['eJ'].hi), bA['lV'], float(bV['lV'].hi), bA['lVp'], -lg(bV['Vlb'].lo),
                          bA['lcnt'], lg(bV['cnt'].hi), bA['lodd'], lg(bV['odd'].hi), bA['L'], float(bV['Lam'].hi),
                          bA['lbar'], float((bV['U'] / bV['cnt']).hi) if bV['cnt'].lo > 0 else 0.0))
fout.close()
out = open(os.path.join(here, 'compare_k%d.log' % k), 'w')
def P(*a):
    s = ' '.join(str(x) for x in a)
    print(s); out.write(s + '\n')
P('k=%d: %d cells; classes: tab (y<=W) %d, mixed (z1<W<y) %d, out (z1>=W) %d' % (k, len(rows), sum(1 for r in rows if r[1] == 'tab'), sum(1 for r in rows if r[1] == 'mixed'), sum(1 for r in rows if r[1] == 'out')))
P('differences  (A5 - V2); upper-bound quantities should be >= 0 [A5 more conservative], lower-bound ones (lam, logVlb, logLHS, margin) <= 0')
P('%-8s %-6s %12s %12s %8s %8s' % ('quantity', 'class', 'min(A5-V2)', 'max(A5-V2)', 'argmin', 'argmax'))
for n in names:
    for cls in ('tab', 'mixed', 'out'):
        ds = [(a5[n] - v2[n], ci) for ci, c, a5, v2 in rows if c == cls and not (math.isinf(a5[n]) and math.isinf(v2[n]))]
        if not ds:
            continue
        mn = min(ds); mx = max(ds)
        P('%-8s %-6s %12.3e %12.3e %8d %8d' % (n, cls, mn[0], mx[0], mn[1], mx[1]))
P('')
P('per-block quantities (A5 - V2):  eJ, lV(-logV upper), lVp(-log Vlb), lcnt, lodd, Lambda_up, lbar ; by block kind')
bn = ['eJ(rel)', 'lV', 'lVp', 'lcnt', 'lodd', 'Lam', 'lbar']
for kind in ('tab-exact', 'tab-big', 'straddle', 'out'):
    sel = [b for b in blockrows if (b[2] == 'tab' and b[3] and kind == 'tab-exact') or (b[2] == 'tab' and not b[3] and kind == 'tab-big') or b[2] == kind]
    if not sel:
        continue
    P(' kind %-10s  (%d blocks)' % (kind, len(sel)))
    for j, nm in enumerate(bn):
        ds = []
        for b in sel:
            x, y = b[6 + 2 * j], b[7 + 2 * j]
            if math.isinf(x) and math.isinf(y):
                continue
            if nm == 'eJ(rel)':
                dd = (x - y) / y if y > 0 else (0.0 if x == 0 else float('inf'))
            else:
                dd = x - y
            ds.append((dd, b[0], b[1]))
        if ds:
            mn = min(ds); mx = max(ds)
            P('   %-8s min %12.3e (cell %d blk %d)   max %12.3e (cell %d blk %d)' % (nm, mn[0], mn[1], mn[2], mx[0], mx[1], mx[2]))
vc = {}
for b in blockrows:
    vc[b[4]] = vc.get(b[4], 0) + 1
P('Vlb case counts over all blocks (V2):', vc)
# cells where V2 margin < A5 margin
neg = [(a5['margin'] - v2['margin'], ci) for ci, c, a5, v2 in rows if a5['margin'] > v2['margin']]
P('cells where A5 margin exceeds V2 (mirror) margin: %d ; worst %s' % (len(neg), sorted(neg, reverse=True)[:5]))
neg = [(a5['logT0'] - v2['logT0'], ci) for ci, c, a5, v2 in rows if a5['logT0'] < v2['logT0']]
P('cells where A5 log T0 < V2 log T0 (A5 upper bound too small): %d ; worst %s' % (len(neg), sorted(neg)[:5]))
out.close()
