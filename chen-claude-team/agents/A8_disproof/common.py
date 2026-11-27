"""A8_disproof common helpers (standard library only).

P2 = {m >= 2 : Omega(m) <= 2}.  For even N > 6 the only relevant small m are ODD
(m even => N-m even > 2 unless m = N-2), so the "anchors" are the odd P2 numbers.
"""
import math
from math import gcd, isqrt, prod


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(2, n + 1) if s[i]]


def odd_p2_upto(M):
    """Sorted odd m in [3, M] with Omega(m) <= 2 (odd primes and odd semiprimes)."""
    spf = list(range(M + 1))
    for i in range(2, isqrt(M) + 1):
        if spf[i] == i:
            for j in range(i * i, M + 1, i):
                if spf[j] == j:
                    spf[j] = i
    out = []
    for m in range(3, M + 1, 2):
        f = spf[m]
        if f == m or spf[m // f] == m // f:
            out.append(m)
    return out


def is_sprp(n, a):
    """Strong probable prime test to base a (n odd > 2). False => n is PROVEN composite."""
    a %= n
    if a == 0:
        return True
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    x = pow(a, d, n)
    if x == 1 or x == n - 1:
        return True
    for _ in range(s - 1):
        x = x * x % n
        if x == n - 1:
            return True
    return False


P13 = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
PSI13 = 3317044064679887385961981  # Sorenson-Webster: least strong pseudoprime to the first 13 prime bases
_SMALL = primes_upto(1000)


def is_prp(n, nbases=13):
    """Probable-prime test: trial division + strong test to the first `nbases` primes.
    For n < PSI13 with nbases >= 13 this is deterministic (Sorenson-Webster, Math. Comp. 86 (2017))."""
    if n < 2:
        return False
    for p in _SMALL[:25]:
        if n % p == 0:
            return n == p
    for a in _SMALL[:nbases]:
        if not is_sprp(n, a):
            return False
    return True


def miller_grh(n):
    """Miller's test: strong test to every prime base a <= 2 ln(n)^2.
    Under GRH for Dirichlet L-functions (Bach 1990) this is a deterministic primality proof;
    unconditionally it is a (very strong) probable-prime test.  Returns (bool, number_of_bases)."""
    if n < 2:
        return False, 0
    if n < 4:
        return True, 0
    if n % 2 == 0:
        return False, 0
    bound = int(2 * math.log(n) ** 2) + 1
    cnt = 0
    for a in primes_upto(bound):
        if a >= n:
            break
        cnt += 1
        if n % a == 0:
            return False, cnt
        if not is_sprp(n, a):
            return False, cnt
    return True, cnt


# ---------------- unconditional N-1 (Pocklington) proofs for moderately sized numbers ---------------
_TD = primes_upto(200000)


def _rho(n, maxit=400000):
    if n % 2 == 0:
        return 2
    for c in (1, 3, 5, 7, 11):
        y, r, q, g = 2, 1, 1, 1
        it = 0
        x = ys = y
        while g == 1 and it < maxit:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(128, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = gcd(q, n)
                k += 128
                it += 128
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(abs(x - ys), n)
        if 1 < g < n:
            return g
    return None


def prove_prime(n, depth=0):
    """Return a Pocklington certificate (nested dict) proving n prime, or None if not found.
    Certificate: {'n':n,'F':[(q,e,a,subcert),...]} with prod q^e = F | n-1, F^2 > n,
    a^(n-1)=1 mod n and gcd(a^((n-1)/q)-1, n)=1 for each q; q proven prime recursively.
    For n < 4e10 the certificate is {'n':n,'trial':True} (trial division by all primes <= 2e5)."""
    if n < 2:
        return None
    if n < 40000000000:
        for p in _TD:
            if p * p > n:
                break
            if n % p == 0:
                return None
        return {"n": n, "trial": True}
    if not is_prp(n):
        return None
    R = n - 1
    fac = {}
    for p in _TD:
        if R % p == 0:
            e = 0
            while R % p == 0:
                R //= p
                e += 1
            fac[p] = e
        if p * p > R:
            break
    stack = [R] if R > 1 else []
    F = prod(p**e for p, e in fac.items())
    unproven = []
    while stack and F * F <= n:
        c = stack.pop()
        if c == 1:
            continue
        if is_prp(c):
            fac[c] = fac.get(c, 0) + 1
            F *= c
            continue
        d = _rho(c)
        if d is None:
            unproven.append(c)
            continue
        stack.append(d)
        stack.append(c // d)
    if F * F <= n:
        return None
    items = []
    for q, e in sorted(fac.items()):
        sub = prove_prime(q, depth + 1)
        if sub is None:
            return None
        a_ok = None
        for a in _SMALL:
            if pow(a, n - 1, n) != 1:
                return None
            if gcd(pow(a, (n - 1) // q, n) - 1, n) == 1:
                a_ok = a
                break
        if a_ok is None:
            return None
        items.append((q, e, a_ok, sub))
    return {"n": n, "F": items}


def verify_cert(c):
    """Independent re-check of a prove_prime certificate. Returns True iff it proves c['n'] prime."""
    n = c["n"]
    if c.get("trial"):
        if n < 2 or n >= 40000000000:
            return False
        for p in _TD:
            if p * p > n:
                break
            if n % p == 0:
                return False
        return True
    F = 1
    for q, e, a, sub in c["F"]:
        if sub["n"] != q or not verify_cert(sub):
            return False
        if (n - 1) % (q**e) != 0:
            return False
        if pow(a, n - 1, n) != 1 or gcd(pow(a, (n - 1) // q, n) - 1, n) != 1:
            return False
        F *= q**e
    return F * F > n


def cert_to_json(c):
    if c.get("trial"):
        return {"n": str(c["n"]), "trial": True}
    return {"n": str(c["n"]), "F": [[str(q), e, a, cert_to_json(s)] for q, e, a, s in c["F"]]}


# ---------------- w(N) search core ----------------
class Shield:
    """Fast evaluation of w(N) = least m in P2 with N-m prime, for huge even N (N >> M).

    Anchors: odd P2 numbers <= M.  For each odd prime l <= B and residue a, a bitmask of the
    anchors m = a (mod l); then the anchors with l | N-m are masks[l][N mod l]."""

    def __init__(self, M, B=500):
        self.M, self.B = M, B
        self.anc = odd_p2_upto(M)
        self.n = len(self.anc)
        self.sp = [p for p in primes_upto(B) if p > 2]
        self.masks = []
        for l in self.sp:
            ms = [0] * l
            for i, m in enumerate(self.anc):
                ms[m % l] |= 1 << i
            self.masks.append(ms)
        self.full = (1 << self.n) - 1
        # Mertens-type factor: P(n prime | n coprime to all primes <= B) ~ self.mert / ln n
        self.mert = prod(p / (p - 1) for p in [2] + self.sp)

    def alive_mask(self, N):
        dead = 0
        for l, ms in zip(self.sp, self.masks):
            dead |= ms[N % l]
        return self.full & ~dead

    def w(self, N):
        """Return (w, t, idx): w = least anchor m with N-m a probable prime (strong to 13 bases),
        t = number of sieve-surviving anchors below w that were (provably) composite,
        idx = index of w among anchors.  (None, t, None) if no anchor <= M works."""
        alive = self.alive_mask(N)
        t = 0
        anc = self.anc
        while alive:
            b = alive & -alive
            alive ^= b
            m = anc[b.bit_length() - 1]
            n = N - m
            if pow(2, n - 1, n) == 1 and is_prp(n):
                return m, t, b.bit_length() - 1
            t += 1
        return None, t, None


def exp222_floor():
    """floor(exp(222)) computed with decimal at high precision."""
    from decimal import Decimal, getcontext

    getcontext().prec = 150
    return int(Decimal(222).exp())
