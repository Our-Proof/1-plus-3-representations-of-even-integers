# -*- coding: utf-8 -*-
"""gen_cells.py -- produce the certificate cells_k<k>.json (search only; correctness is established
by verify.py which re-checks every cell with wsieve.check_cell).
usage: python gen_cells.py <k> <L_end>"""
import math, json, sys, random, time
import wsieve as ws
import search as se

def main():
    k = int(sys.argv[1])
    L_end = float(sys.argv[2])
    ws.build_tables()
    se.MODE[0] = "balanced"
    rng = random.Random(2026)
    La = 42.8328                      # < log(4e18) = 42.83282603...
    p = dict(u=3.7 if k == 4 else 4.3, v=14.3, a0=0, cs=[2.54, 2.9, 2.11], lfin=2.365, afin=4, Q2=1413)
    cells = []
    t0 = time.time()
    tau = 0.01
    while La < L_end:
        tau = min(0.01, tau * 2)
        while True:
            Lb = La * (1 + tau)
            sc, cell = se.score(k, La, Lb, p)
            if sc < 30.0 + 200.0 * 0.02 or cell is None:
                sc, p2, cell2 = se.optimize(k, La, Lb, init=p, seeds=1 if sc > -50 else 3, iters=400, rng=rng)
                if p2 is not None and cell2 is not None:
                    p, cell = p2, cell2
            good = False
            if cell is not None:
                ok, lL, lR, info = ws.check_cell(k, La, Lb, cell[0], p["Q2"], cell[1])
                good = ok and (lL - lR) >= 0.3 and info["bracket"] >= 1e-3
            if good:
                sc = lL - lR
                break
            tau /= 2
            if tau < 2e-4:
                print("FAILED at La=%r (best score %r)" % (La, sc)); json.dump(cells, open("cells_k%d_partial.json" % k, "w")); sys.exit(1)
        ly, blocks = cell
        cells.append(dict(k=k, La=La, Lb=Lb, ly=ly, Q2=p["Q2"], blocks=[list(b) for b in blocks], margin=sc, bracket=info["bracket"]))
        if len(cells) % 50 == 0:
            print("cell %d: La=%.4f Lb=%.4f margin=%.3f tau=%.4f  (%.0fs)" % (len(cells), La, Lb, sc, tau, time.time() - t0)); sys.stdout.flush()
        La = Lb
    json.dump(cells, open("cells_k%d.json" % k, "w"))
    print("done: %d cells, covering log N in [%.6f, %.6f]; min margin %.4f; min bracket %.5f" % (len(cells), cells[0]["La"], cells[-1]["Lb"], min(c["margin"] for c in cells), min(c["bracket"] for c in cells)))

if __name__ == "__main__":
    main()
