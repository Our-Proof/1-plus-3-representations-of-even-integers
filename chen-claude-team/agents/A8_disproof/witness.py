"""A8: certify the record witnesses of the random search (wrand_results.json).

For each size d the top-2 (N, w):
  (1) rigorous lower bound  w(N) >= w : for every m in P2, m < w, N-m is PROVEN composite
      (m even: N-m even > 2; m odd: explicit prime divisor <= 2000, or failed Fermat/strong test);
  (2) primality of p = N - w : unconditional Pocklington N-1 certificate when the partial factorisation
      succeeds (attempted for p < 1e41), re-verified by verify_cert; otherwise Miller's test to all prime
      bases <= 2 ln^2 p (deterministic under Dirichlet-GRH [Bach 1990], strong probable prime otherwise).
Usage: python witness.py   -> witness_table.txt, witness_certs.json
"""
import json, math, time
from collections import Counter
from common import odd_p2_upto, primes_upto, is_sprp, prove_prime, verify_cert, cert_to_json, miller_grh

SMALL = primes_upto(2000)


def lower_bound(N, w):
    kinds = Counter()
    for m in odd_p2_upto(w - 1):
        n = N - m
        if any(n % p == 0 for p in SMALL):
            kinds["divisor<=2000"] += 1
        elif pow(2, n - 1, n) != 1:
            kinds["Fermat-2 fails"] += 1
        elif not all(is_sprp(n, a) for a in (2, 3, 5, 7, 11, 13)):
            kinds["strong test fails"] += 1
        else:
            return False, kinds
    return True, kinds


def main():
    res = json.load(open("wrand_results.json"))
    lines = ["# d | N | w(N) | w/ln^2 N | lower bound w(N)>=w certified (how) | primality of p=N-w"]
    certs = []
    for d in sorted(res, key=int):
        for top in res[d]["top"][:2]:
            N, w = int(top["N"]), top["w"]
            ok, kinds = lower_bound(N, w)
            p = N - w
            t0 = time.time()
            cert = prove_prime(p) if p < 10**41 else None
            if cert is not None and verify_cert(cert):
                how = "PROVEN (Pocklington N-1 certificate, unconditional; re-verified)"
                certs.append(dict(N=str(N), w=w, p=str(p), cert=cert_to_json(cert)))
            else:
                mg, nb = miller_grh(p)
                how = f"Miller test, all {nb} prime bases <= 2ln^2 p: {'pass' if mg else 'FAIL'} (proof under Dirichlet-GRH; strong PRP unconditionally)"
                certs.append(dict(N=str(N), w=w, p=str(p), miller_bases=nb, miller=mg))
            lines.append(f"{d} | {N} | {w} | {w/math.log(N)**2:.4f} | {ok} {dict(kinds)} | {how} [{time.time()-t0:.1f}s]")
            print(lines[-1], flush=True)
    open("witness_table.txt", "w").write("\n".join(lines) + "\n")
    json.dump(certs, open("witness_certs.json", "w"))


if __name__ == "__main__":
    main()
