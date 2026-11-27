#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
chenlib.py -- 公共库: Buchstab omega、Dickman rho、推广的陈氏型泛函族、光滑权常数。

泛函族 (u, bs, lam; R) —— "半权 + 直接转换"族:
   z = N^{1/u},  y1 = N^{bs}  (1/u < bs <= 1/3),
   权  w(n) = 1 - lam * #{p | n : z <= p < y1}      (n 无 < z 的素因子).
   坏数 (Omega(n) >= R+1) 中权仍为正者用"转换"直接扣除:
      j = 0 个小素因子 (全部素因子 >= y1): 权 1
      j = 1: 权 (1-lam);   j = 2: 权 (1-2 lam)_+ ;   (要求 lam >= 1/3, 故 j>=3 无需处理)
   R = 2:  #{p: N-p = P_2} >= sum_{A} w(n) - sum_j (1-j lam)_+ #(A ∩ B_j)
   bs = 1/3, lam = 1/2 即陈景润/Nathanson 的原始不等式 (此时 B_0 = 空, B_1 = {p1 p2 p3}).

以 SG*N/log^2 N 为单位的主项:
   M = e^{-g} u [ f(th1 u) - lam * I(th1;u,bs) ] - (e^{-g} s2 F(s2)/th2) * mu_tot,
   I = int_{1/u}^{bs} F(u(th1-b)) db/b,
   mu_tot = mu0 + (1-lam) mu1 + (1-2lam)_+ mu2      (各 B_j 的密度, 单位 N/log N).
"""
import math
from sievefun import LinearSieve, quad, EG, EULER_GAMMA

EMG = 1.0 / EG
SG_MIN = 1.3203236316937391   # 2*C2, SG(N) 的最小值 (N = 2^k 等)


class _Table:
    """函数值表 + 单位区间内 4 点 Lagrange 插值."""

    def __init__(self, n, smax):
        self.n, self.h, self.smax = n, 1.0 / n, smax
        self.Y = [0.0] * (smax * n + 1)

    def advance(self, k, g):
        """Y on [k,k+1] = Y(k) + cumulative integral of g (n+1 samples on [k,k+1])."""
        n, h, Y = self.n, self.h, self.Y
        base = k * n
        acc = Y[base]
        for j in range(0, n, 2):
            one = h / 12.0 * (5.0 * g[j] + 8.0 * g[j + 1] - g[j + 2])
            two = h / 3.0 * (g[j] + 4.0 * g[j + 1] + g[j + 2])
            Y[base + j + 1] = acc + one
            Y[base + j + 2] = acc + two
            acc += two

    def __call__(self, s):
        n, Y = self.n, self.Y
        if s >= self.smax:
            return Y[-1]
        x = s * n
        i = int(x)
        k = i // n
        lo, hi = k * n, (k + 1) * n
        i0 = max(lo, min(i - 1, hi - 3))
        t = x - i0
        y0, y1, y2, y3 = Y[i0], Y[i0 + 1], Y[i0 + 2], Y[i0 + 3]
        return (y0 * (t - 1) * (t - 2) * (t - 3) / (-6.0) + y1 * t * (t - 2) * (t - 3) / 2.0
                + y2 * t * (t - 1) * (t - 3) / (-2.0) + y3 * t * (t - 1) * (t - 2) / 6.0)


class Buchstab:
    """omega(t): (t omega)' = omega(t-1), omega = 1/t on [1,2]."""

    def __init__(self, n=2000, smax=24):
        T = _Table(n, smax)
        for i in range(0, 2 * n + 1):
            T.Y[i] = 1.0 if i >= n else 0.0      # H = t*omega = 1 on [1,2]
        for k in range(2, smax):
            base = (k - 1) * n
            g = [T.Y[base + j] / ((base + j) * T.h) for j in range(n + 1)]
            T.advance(k, g)
        self.T = T

    def __call__(self, t):
        if t < 1.0:
            return 0.0
        if t <= 2.0:
            return 1.0 / t
        if t >= self.T.smax:
            return EMG
        return self.T(t) / t


class Dickman:
    """rho(t): t rho' = -rho(t-1), rho = 1 on [0,1]."""

    def __init__(self, n=2000, smax=24):
        T = _Table(n, smax)
        for i in range(0, n + 1):
            T.Y[i] = 1.0
        for k in range(1, smax):
            base = (k - 1) * n
            g = [-T.Y[base + j] / ((k * n + j) * T.h) for j in range(n + 1)]
            T.advance(k, g)
        self.T = T

    def __call__(self, t):
        if t <= 0:
            return 0.0
        if t <= 1.0:
            return 1.0
        if t >= self.T.smax:
            return 0.0
        return self.T(t)


S = LinearSieve(n=2000, smax=20)
OM = Buchstab()
RHO = Dickman()


# ------------------------------------------------------------------ pattern densities
def P2dens(t, bs):
    """#{m <= N^t : m = p p', p,p' >= N^bs} / (N^t/log N)."""
    if t < 2.0 * bs:
        return 0.0
    return math.log((t - bs) / bs) / t


def P3dens(t, bs):
    if t < 3.0 * bs:
        return 0.0
    return quad(lambda b: math.log((t - 2.0 * b) / b) / (b * (t - b)), bs, t / 3.0, 24, pieces=2)


def rough_dens(t, bs):
    """#{m <= N^t : m 无 < N^bs 的素因子, m>1} / (N^t / log N)."""
    return OM(t / bs) / bs


def mu0(bs, R=2):
    v = rough_dens(1.0, bs) - 1.0 - P2dens(1.0, bs)
    if R >= 3:
        v -= P3dens(1.0, bs)
    return max(v, 0.0)


def mu1(u, bs, R=2):
    def g(b1):
        t = 1.0 - b1
        v = rough_dens(t, bs) - 1.0 / t
        if R >= 3:
            v -= P2dens(t, bs)
        return v / b1
    return max(quad(g, 1.0 / u, bs, 24, pieces=4), 0.0)


def mu2(u, bs, R=2):
    lo = 1.0 / u

    def inner(b1):
        def g(b2):
            t = 1.0 - b1 - b2
            v = rough_dens(t, bs)
            if R >= 3:
                v -= 1.0 / t
            return v / b2
        return quad(g, b1, bs, 16, pieces=2) / b1
    return max(quad(inner, lo, bs, 16, pieces=2), 0.0)


# ------------------------------------------------------------------ sieve-side integrals on a beta grid
HB = 0.0005   # beta 网格步长


def cum_tables(theta1, u, bmax=1.0 / 3.0):
    """返回 (betas, I_cum, K_cum):  I_cum[j] = int_{1/u}^{beta_j} Fc(u(th1-b)) db/b,
       K_cum[j] = int_{1/u}^{beta_j} rho(u(th1-b)) db/b  (复合梯形, 步长 HB; 端点修正用 GL)."""
    cap = 2.0 / theta1
    lo = 1.0 / u

    def gF(b):
        s = u * (theta1 - b)
        if s <= 0:
            return cap / b
        return min(S.F(s), cap) / b

    def gK(b):
        return RHO(u * (theta1 - b)) / b

    j0 = int(math.ceil(lo / HB - 1e-12))
    j1 = int(math.floor(bmax / HB + 1e-12))
    betas, Ic, Kc = [lo], [0.0], [0.0]
    b_prev = lo
    accI = accK = 0.0
    fprev, kprev = gF(lo), gK(lo)
    for j in range(j0, j1 + 2):
        b = j * HB if j <= j1 else bmax
        if b <= b_prev + 1e-15:
            continue
        fb, kb = gF(b), gK(b)
        accI += 0.5 * (fprev + fb) * (b - b_prev)
        accK += 0.5 * (kprev + kb) * (b - b_prev)
        betas.append(b)
        Ic.append(accI)
        Kc.append(accK)
        b_prev, fprev, kprev = b, fb, kb
    return betas, Ic, Kc


def I_exact(theta1, u, bs):
    """高精度 I(th1;u,bs) (GL 求积, 断点分段)."""
    cap = 2.0 / theta1
    lo, hi = 1.0 / u, bs

    def g(b):
        s = u * (theta1 - b)
        if s <= 0:
            return cap / b
        return min(S.F(s), cap) / b
    pts = {lo, hi}
    for sk in (0.0, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 9.0, 2.0 * EG / cap):
        b = theta1 - sk / u
        if lo < b < hi:
            pts.add(b)
    pts = sorted(pts)
    return sum(quad(g, a, b, 24, pieces=2) for a, b in zip(pts[:-1], pts[1:]))


def Csw(s2):
    """转换筛的上界因子 e^{-g} s2 F(s2) (s2<=3 时 = 2)."""
    return EMG * s2 * S.F(s2)


def M_exact(theta1, theta2, u, bs, lam, R=2, s2=3.0):
    sp = EMG * u * (S.f(theta1 * u) - lam * I_exact(theta1, u, bs))
    mt = mu0(bs, R) + (1 - lam) * mu1(u, bs, R) + max(1 - 2 * lam, 0.0) * mu2(u, bs, R)
    return sp - Csw(s2) / theta2 * mt, sp, mt


# ------------------------------------------------------------------ grids and precomputation
class Family:
    """预计算网格上的 mu0, mu1, mu2; 以及按 theta1 的 I, K 表."""

    def __init__(self, R=2, us=None, dbs=0.01, lams=(1.0 / 3.0, 0.5, 1.0)):
        self.R = R
        self.us = us or [3.5 + 0.5 * i for i in range(0, 28)]       # 3.5 .. 17
        self.lams = lams
        self.dbs = dbs
        self.grid = []          # list of (u, bs, mu0, mu1, mu2)
        nb = int(round((1.0 / 3.0) / dbs))
        bsl = [k * dbs for k in range(1, nb + 1)] + [1.0 / 3.0]
        self.mu0 = {bs: mu0(bs, R) for bs in bsl}
        for u in self.us:
            for bs in bsl:
                if bs <= 1.0 / u + 1e-9:
                    continue
                self.grid.append((u, bs, self.mu0[bs], mu1(u, bs, R), mu2(u, bs, R)))
        self._cache = {}

    def tables(self, theta1):
        """对给定 theta1: 返回 dict (u,bs) -> (f-term, I, K)."""
        key = round(theta1, 6)
        if key in self._cache:
            return self._cache[key]
        out = {}
        for u in self.us:
            betas, Ic, Kc = cum_tables(theta1, u)
            ft = S.f(theta1 * u)
            # map bs -> index
            idx = {}
            for j, b in enumerate(betas):
                idx[round(b, 7)] = j
            for (uu, bs, m0, m1, m2) in self.grid:
                if uu != u:
                    continue
                j = idx.get(round(bs, 7))
                if j is None:
                    # nearest
                    j = min(range(len(betas)), key=lambda t: abs(betas[t] - bs))
                out[(u, bs)] = (ft, Ic[j], Kc[j])
        self._cache[key] = out
        return out

    def best(self, theta1, theta2, s2=3.0, restrict=None):
        """max over (u,bs,lam) of 主项 M. restrict: 可选谓词 (u,bs,lam)->bool."""
        tb = self.tables(theta1)
        cs = Csw(s2) / theta2
        best = (-1e18, None)
        for (u, bs, m0, m1, m2) in self.grid:
            ft, I, K = tb[(u, bs)]
            for lam in self.lams:
                if restrict and not restrict(u, bs, lam):
                    continue
                mt = m0 + (1 - lam) * m1 + max(1 - 2 * lam, 0.0) * m2
                val = EMG * u * (ft - lam * I) - cs * mt
                if val > best[0]:
                    best = (val, (u, bs, lam, mt))
        return best

    def theta_min(self, lo=0.2, hi=0.6, diff=0.0, theta2_fixed=None, theta1_fixed=None, restrict=None):
        def val(t):
            if theta2_fixed is not None:
                return self.best(t, theta2_fixed, restrict=restrict)[0]
            if theta1_fixed is not None:
                return self.best(theta1_fixed, t, restrict=restrict)[0]
            return self.best(t, t - diff, restrict=restrict)[0]
        if val(hi) <= 0:
            return float('nan')
        if val(lo) > 0:
            return lo
        for _ in range(22):
            mid = 0.5 * (lo + hi)
            if val(mid) > 0:
                hi = mid
            else:
                lo = mid
        return 0.5 * (lo + hi)


# ------------------------------------------------------------------ smooth-weight constants
def _absW(t, shifts, fact):
    """|W(1/2+it)| for W(s) = fact / prod (s + c), c in shifts."""
    p = fact
    for c in shifts:
        p /= math.hypot(0.5 + c, t)
    return p


def weight_consts(a, b):
    """w(x) = x^a (1-x)^b on [0,1].  W(s) = b!/prod_{j=0}^b (s+a+j).
    返回 (W1, A0, A1, A0sw):
       rho_w(f) = A0*log(f/(2 pi)) + A1 ~ (1/W1) sum_gamma |W(1/2+i gamma)|   (零点密度 log(f(|t|+3)/2pi)/2pi)
       A0sw = (1/(2 pi W1)) int |Wt(1/2+it)| dt,  Wt = w(1-x) 的 Mellin 变换 (转换项用)."""
    sh = [a + j for j in range(b + 1)]
    fact = math.factorial(b)
    W1 = fact
    for c in sh:
        W1 /= (1.0 + c)
    shs = [b + j for j in range(a + 1)]
    facts = math.factorial(a)

    def integ(fun):
        tot = 0.0
        edges = [0.0, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 128.0, 256.0, 512.0, 1024.0, 4096.0, 16384.0,
                 65536.0, 262144.0, 1048576.0]
        for lo, hi in zip(edges[:-1], edges[1:]):
            tot += quad(fun, lo, hi, 24, pieces=2)
        return 2.0 * tot
    A0 = integ(lambda t: _absW(t, sh, fact)) / (2 * math.pi * W1)
    A1 = integ(lambda t: _absW(t, sh, fact) * math.log(t + 3.0)) / (2 * math.pi * W1)
    A0sw = integ(lambda t: _absW(t, shs, facts)) / (2 * math.pi * W1) if a >= 1 else float('inf')
    return W1, A0, A1, A0sw


if __name__ == "__main__":
    print("omega(2)=%.10f (0.5)  omega(3)=%.10f ((1+log2)/3=%.10f)  omega(10)=%.12f  e^-g=%.12f"
          % (OM(2.0), OM(3.0), (1 + math.log(2)) / 3, OM(10.0), EMG))
    print("rho(2)=%.10f (1-log2=%.10f)  rho(3)=%.10f (0.0486083883)  rho(4)=%.10f (0.0049109256)  rho(5)=%.10f (0.0003547247)"
          % (RHO(2.0), 1 - math.log(2), RHO(3.0), RHO(4.0), RHO(5.0)))
    print("mu0(1/3)=%.3e (应为 0)   mu1(10,1/3)=%.8f  (应= c(10) = 0.49099..)" % (mu0(1.0 / 3.0), mu1(10.0, 1.0 / 3.0)))
    print("M_exact(1/2,1/2,u=10,bs=1/3,lam=1/2) = %.6f  (应 = 0.34476, 即陈氏单位 0.6895)" % M_exact(0.5, 0.5, 10.0, 1.0 / 3.0, 0.5)[0])
    for (a, b) in ((0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (1, 3), (3, 3)):
        W1, A0, A1, A0sw = weight_consts(a, b)
        print("w=x^%d(1-x)^%d: W1=%.5f A0=%.4f A1=%.4f  rho_w(e^17)=%.2f rho_w(e^40)=%.2f  A0sw=%.4f"
              % (a, b, W1, A0, A1, A0 * (17 - math.log(2 * math.pi)) + A1, A0 * (40 - math.log(2 * math.pi)) + A1, A0sw))
