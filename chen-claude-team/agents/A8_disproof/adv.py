"""A8 task 4(b): adversarial (CRT) construction of even N in the gap with w(N) as large as possible.

Idea.  Anchors = odd P2 numbers m <= M.  Choosing N = a_l (mod l) for a wheel prime l makes l | N-m
for every anchor m = a_l (mod l), i.e. kills those anchors deterministically.  One residue class per
wheel prime l <= L is chosen (greedy + coordinate descent) to kill as many anchors <= M as possible.
The surviving anchors must then be composite "by luck"; we scan N = r + k*Q (Q = prod of wheel primes)
inside [GAP_LO, floor(e^222)) and keep the k with the largest w(N).

Usage:
  python adv.py table                 -> adv_table.txt   (survivor counts s(L,M), expectation E, room)
  python adv.py search L M K [procs]  -> adv_search.json, adv_search.txt
  python adv.py verify                -> re-verifies the certificates in adv_search.json
"""
import json, math, random, sys, time
from collections import Counter
from math import prod, log
from multiprocessing import Pool
from common import primes_upto, odd_p2_upto, is_prp, is_sprp, miller_grh, exp222_floor

GAP_LO = 4000000002231369730
LN_TOP = 222.0


def cover(anchors, wheel, sweeps=40, order=None):
    """One residue per wheel prime, maximising the number of covered anchors.
    Returns (res: dict l->a, survivors: list)."""
    alive = anchors
    res = {}
    for l in (order or wheel):
        cnt = Counter(m % l for m in alive)
        a = max(cnt, key=cnt.get) if cnt else 0
        res[l] = a
        alive = [m for m in alive if m % l != a]
    cov = dict.fromkeys(anchors, 0)
    for l, a in res.items():
        for m in anchors:
            if m % l == a:
                cov[m] += 1
    improved = True
    while improved and sweeps > 0:
        improved = False
        sweeps -= 1
        for l in wheel:
            a0 = res[l]
            cnt = Counter()
            for m in anchors:
                c = cov[m]
                if c == 0:
                    cnt[m % l] += 1
                elif c == 1 and m % l == a0:
                    cnt[a0] += 1
            if not cnt:
                continue
            a = max(cnt, key=cnt.get)
            if cnt[a] > cnt[a0]:
                for m in anchors:
                    r = m % l
                    if r == a0:
                        cov[m] -= 1
                    elif r == a:
                        cov[m] += 1
                res[l] = a
                improved = True
    return res, [m for m in anchors if cov[m] == 0]


def crt(res):
    """Even r (mod Q=2*prod l) with r = a_l (mod l)."""
    r, Q = 0, 2
    for l, a in sorted(res.items()):
        # find t: r + t*Q = a (mod l)
        t = (a - r) * pow(Q, -1, l) % l
        r += t * Q
        Q *= l
    return r, Q


def table():
    P = primes_upto(300)
    Ls = [3, 5, 7, 11, 13, 19, 31, 61, 101, 151, 199, 211, 223, 229]
    Ms = [1000, 2000, 4096, 10000, 20000, 50000, 100000, 200000, 400000]
    out = ["# Wheel = odd primes <= L, one residue class each (greedy + coordinate descent), N < e^222 (ln N = 222 used for all probabilities).",
           "# anchors(M) = #odd P2 <= M;  s = surviving anchors;  E = s * mert(L)/222 = expected number of primes among N-m (m surviving);",
           "# room = 222 - theta(L) = ln(#N < e^222 in the residue class);  margin = room - E  (>=0: an N with w(N) > M is heuristically expected to exist).",
           "# L theta(L) room mert(L) | M anchors s s/anchors avg_model_fraction E margin"]
    best = {}
    for M in Ms:
        anchors = odd_p2_upto(M)
        for L in Ls:
            wheel = [p for p in P if 3 <= p <= L]
            theta = sum(log(p) for p in P if p <= L)
            mert = prod(p / (p - 1) for p in P if p <= L)
            sw = 40 if M <= 20000 else (6 if M <= 100000 else 2)
            res, surv = cover(anchors, wheel, sweeps=sw)
            E = len(surv) * mert / LN_TOP
            room = LN_TOP - theta
            avg = prod(1 - 1 / (p - 1) for p in wheel)
            out.append(f"{L} {theta:.2f} {room:.2f} {mert:.3f} | {M} {len(anchors)} {len(surv)} {len(surv)/len(anchors):.4f} {avg:.4f} {E:.2f} {room-E:+.2f}")
            print(out[-1], flush=True)
            if room - E >= 0:
                best[M] = max(best.get(M, -1e9), room - E)
    out.append("# M with some L giving margin >= 0: " + ", ".join(f"{M}(+{v:.1f})" for M, v in sorted(best.items())))
    open("adv_table.txt", "w").write("\n".join(out) + "\n")


# ----------------------------- search -----------------------------
_G = {}


def _init(r, Q, surv, B, L):
    sp = [p for p in primes_upto(B) if p > L]
    masks = []
    for l in sp:
        ms = [0] * l
        for i, m in enumerate(surv):
            ms[m % l] |= 1 << i
        masks.append(ms)
    _G.update(r=r, Q=Q, surv=surv, sp=sp, masks=masks, rl=[r % l for l in sp], Ql=[Q % l for l in sp], full=(1 << len(surv)) - 1)


def _scan(args):
    k0, k1, thresh = args
    g = _G
    r, Q, surv, sp, masks, rl, Ql, full = g["r"], g["Q"], g["surv"], g["sp"], g["masks"], g["rl"], g["Ql"], g["full"]
    hits = []
    ht = Counter()
    n_l = len(sp)
    for k in range(k0, k1):
        N = r + k * Q
        dead = 0
        for i in range(n_l):
            dead |= masks[i][(rl[i] + k * Ql[i]) % sp[i]]
        alive = full & ~dead
        t = 0
        w = None
        while alive:
            b = alive & -alive
            alive ^= b
            m = surv[b.bit_length() - 1]
            n = N - m
            if pow(2, n - 1, n) == 1:
                # below the threshold a Fermat-probable prime just rejects k (no confirmation needed:
                # a false rejection only loses a candidate); above it we confirm with 13 strong bases.
                if m <= thresh or is_prp(n):
                    w = m
                    break
            t += 1
        ht[min(t, 400)] += 1
        if w is None or w > thresh:
            hits.append((w if w is not None else -1, k, t))
    return k1 - k0, hits, dict(ht)


def certify(N, w, small=primes_upto(2000)):
    """Rigorous check that N-m is composite for every m in P2 with 2 <= m < w  (so w(N) >= w)."""
    kinds = Counter()
    for m in odd_p2_upto(w - 1):
        n = N - m
        d = next((p for p in small if n % p == 0 and n > p), None)
        if d:
            kinds["small prime divisor"] += 1
        elif pow(2, n - 1, n) != 1:
            kinds["Fermat base 2 fails"] += 1
        elif not all(is_sprp(n, a) for a in (2, 3, 5, 7, 11, 13)):
            kinds["strong test fails"] += 1
        else:
            return False, kinds, m
    # even m: N-m even and > 2 (N-m >= N-w > 2)
    return True, kinds, None


def search(L, M, K, procs=6, B=1000, seed=1):
    P = primes_upto(300)
    wheel = [p for p in P if 3 <= p <= L]
    anchors = odd_p2_upto(M)
    rng = random.Random(seed)
    res, surv = cover(anchors, wheel)
    for trial in range(30):  # randomised restarts of the greedy order
        order = wheel[:]
        head, tail = order[:6], order[6:]
        rng.shuffle(tail)
        r2, s2 = cover(anchors, wheel, order=head + tail)
        if len(s2) < len(surv):
            res, surv = r2, s2
    r, Q = crt(res)
    E222 = exp222_floor()
    kmin = -(-(GAP_LO - r) // Q)
    kmax = (E222 - 1 - r) // Q  # N = r + k Q <= E222-1 < e^222
    Mbig = 4 * M
    big = [m for m in odd_p2_upto(Mbig) if all(m % l != a for l, a in res.items())]
    mert = prod(p / (p - 1) for p in P if p <= L)
    lnN = log(Q) + log(max(kmax, 2))
    E = len(surv) * mert / lnN
    print(f"L={L} M={M} anchors={len(anchors)} survivors={len(surv)} lnQ={log(Q):.3f} k range [{kmin},{kmax}] E={E:.2f} exp(-E)*K={math.exp(-E)*min(K,kmax-kmin+1):.2f}", flush=True)
    # take the top K multipliers (largest N => smallest prime density)
    khi = kmax + 1
    klo = max(kmin, khi - K)
    step = 2000
    tasks = [(a, min(a + step, khi), M) for a in range(klo, khi, step)]
    t0 = time.time()
    tested, hits, ht = 0, [], Counter()
    with Pool(procs, initializer=_init, initargs=(r, Q, big, B, L)) as pool:
        for n, h, d in pool.imap_unordered(_scan, tasks):
            tested += n
            hits += h
            ht.update(d)
    hits.sort(reverse=True)
    wall = time.time() - t0
    out = dict(L=L, M=M, wheel_residues={str(l): a for l, a in sorted(res.items())}, r=str(r), Q=str(Q), lnQ=log(Q), kmin=str(kmin), kmax=str(kmax),
               k_scanned=[klo, khi], tested=tested, anchors=len(anchors), survivors=len(surv), E_model=E, wall=wall,
               n_hits=len(hits), hist_t=sorted(ht.items()), top=[])
    lines = [f"# L={L} M={M} anchors(odd P2<=M)={len(anchors)} wheel-survivors={len(surv)} lnQ={log(Q):.4f} multipliers k in [{klo},{khi}) tested={tested} wall={wall:.1f}s",
             f"# model: P(w>M) = exp(-E), E={E:.3f} -> expected hits {tested*math.exp(-E):.2f}; observed hits (w>M): {len(hits)}"]
    for w, k, t in hits[:10]:
        N = r + k * Q
        if w < 0:
            lines.append(f"k={k}: no prime among anchors <= {Mbig} (extend!)")
            continue
        ok, kinds, bad = certify(N, w)
        p = N - w
        mg, nb = miller_grh(p)
        lines.append(f"N={N}\n   k={k} lnN={log(N):.4f} bits={N.bit_length()} w(N)={w} w/ln^2N={w/log(N)**2:.4f} lower-bound-certified={ok} {dict(kinds)} ; p=N-w Miller({nb} prime bases<=2ln^2 p)={mg}")
        out["top"].append(dict(N=str(N), k=k, w=w, lnN=log(N), certified_lower=ok, kinds=dict(kinds), miller_grh=mg, miller_bases=nb))
    print("\n".join(lines), flush=True)
    open("adv_search.txt", "w").write("\n".join(lines) + "\n")
    json.dump(out, open("adv_search.json", "w"), indent=1)


def verify():
    d = json.load(open("adv_search.json"))
    E222 = exp222_floor()
    for t in d["top"]:
        N, w = int(t["N"]), t["w"]
        assert N % 2 == 0 and GAP_LO <= N < E222
        ok, kinds, bad = certify(N, w)
        mg, nb = miller_grh(N - w)
        print(f"N={N}: in gap; all m in P2, m<{w}: N-m proven composite = {ok} {dict(kinds)}; N-{w} passes Miller test to {nb} prime bases: {mg}")
        assert ok and mg


def mfull():
    """Largest M (on a grid of step 10) for which the greedy wheel <= L kills ALL odd P2 anchors <= M
    deterministically (a lower bound for the true optimum: the cover heuristic is not proven optimal)."""
    P = primes_upto(300)
    out = ["# L theta(L)=ln(wheel modulus/2..) | largest grid M with zero survivors | M/theta(L) | anchors(M)"]
    for L in [13, 31, 61, 101, 151, 199, 229, 239]:
        wheel = [p for p in P if 3 <= p <= L]
        theta = sum(log(p) for p in P if p <= L)
        best, miss, M = 0, 0, 10
        while miss < 8:
            anchors = odd_p2_upto(M)
            _, surv = cover(anchors, wheel)
            if not surv:
                best, miss = M, 0
            else:
                miss += 1
            M += 10
        out.append(f"{L} {theta:.2f} | {best} | {best/theta:.2f} | {len(odd_p2_upto(best))}")
        print(out[-1], flush=True)
    open("adv_mfull.txt", "w").write("\n".join(out) + "\n")


if __name__ == "__main__":
    if sys.argv[1] == "mfull":
        mfull()
    elif sys.argv[1] == "table":
        table()
    elif sys.argv[1] == "search":
        search(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]) if len(sys.argv) > 5 else 6)
    elif sys.argv[1] == "verify":
        verify()
