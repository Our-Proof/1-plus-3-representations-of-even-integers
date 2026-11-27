# -*- coding: utf-8 -*-
"""verify.py -- the complete numerical verification behind THEOREM.md.
usage: python verify.py [k]         (default k = 4)
 1. loads cells_k<k>.json and re-checks EVERY cell with wsieve.check_cell (inequality (I));
 2. checks that the cells cover log N in [log(4e18), L3] without gaps;
 3. runs tail.py (inequality (T)) for log N >= L3.
Exit code 0 iff everything is verified."""
import json, math, sys
import wsieve as ws
import tail

def main():
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    ws.build_tables()
    cells = json.load(open("cells_k%d.json" % k))
    L0 = 42.8328
    # log(4*10^18) = 42.8328260...;  check 4e18 >= exp(L0) rigorously via exp(L0) < 4e18
    assert math.exp(L0) * (1 + 1e-12) < 4e18
    ok_all = True
    prev = None
    minm = math.inf
    minb = math.inf
    worst = None
    for i, c in enumerate(cells):
        assert c["k"] == k
        blocks = [tuple(b) for b in c["blocks"]]
        ok, lLHS, lRHS, info = ws.check_cell(k, c["La"], c["Lb"], c["ly"], c["Q2"], blocks)
        if not ok:
            ok_all = False
            print("cell %d FAILED: La=%r Lb=%r" % (i, c["La"], c["Lb"]), info)
            continue
        if prev is None:
            if not c["La"] <= L0:
                ok_all = False; print("first cell does not start at L0")
        else:
            if not c["La"] <= prev:
                ok_all = False; print("gap before cell %d" % i)
        prev = c["Lb"]
        m = lLHS - lRHS
        minb = min(minb, info["bracket"])
        if m < minm:
            minm, worst = m, i
    okt, out = tail.run(k, verbose=False)
    if not (prev is not None and prev >= out["L3"]):
        ok_all = False; print("cells do not reach L3")
    print("cells: %d, cover log N in [%.4f, %.4f]; minimal log(LHS/RHS) = %.4f at cell %d (La=%.4f)"
          % (len(cells), cells[0]["La"], prev, minm, worst, cells[worst]["La"]))
    print("minimal bracket 1-eta over cells = %.5f" % minb)
    print("tail (log N >= %g): bracket=%.5f  log(main*L^2)=%.3f  log(RHS*L^2)=%.3f  -> %s"
          % (out["L3"], out["bracket"], out["log_mainL2"], out["lRHS_L2"], "ok" if okt else "FAILED"))
    if ok_all and okt:
        print("VERIFIED: T_%d holds for every even N >= 4*10^18 [assuming Dirichlet-GRH via Grenie-Molteni]" % k)
        sys.exit(0)
    print("NOT VERIFIED")
    sys.exit(1)

if __name__ == "__main__":
    main()
