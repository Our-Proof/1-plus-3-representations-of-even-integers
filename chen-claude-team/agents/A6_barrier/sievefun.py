#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
sievefun.py  --  线性筛函数 F, f 的数值求解（纯标准库）

    (s F(s))' = f(s-1),   (s f(s))' = F(s-1),
    F(s) = 2 e^gamma / s  (0 < s <= 3),   f(s) = 0 (0 < s <= 2).

记 P(s) = s F(s), Q(s) = s f(s)，则
    P'(s) = Q(s-1)/(s-1),  Q'(s) = P(s-1)/(s-1).
在步长 h = 1/n 的均匀格点上按整数区间逐段积分；每个整数区间内被积函数解析，
用复合 Simpson（偶数点）+ 三点偏置公式（奇数点）累加，局部误差 O(h^4)·高阶导数。
初始段全部用闭式：P = 2e^gamma (s<=3); Q = 0 (s<=2), Q = 2e^gamma log(s-1) (2<=s<=4)。

命令行自检:  python sievefun.py
"""
import math

EULER_GAMMA = 0.57721566490153286060651209008240243
EG = math.exp(EULER_GAMMA)          # e^gamma = 1.7810724179901979852...
A2 = 2.0 * EG


class LinearSieve:
    def __init__(self, n=2000, smax=14):
        assert n % 2 == 0
        self.n = n
        self.h = 1.0 / n
        self.smax = smax
        m = smax * n
        P = [0.0] * (m + 1)
        Q = [0.0] * (m + 1)
        h = self.h
        # closed forms
        for i in range(0, 3 * n + 1):
            P[i] = A2
        for i in range(2 * n, 4 * n + 1):
            s = i * h
            Q[i] = A2 * math.log(s - 1.0) if s > 1.0 else 0.0
        self.P, self.Q = P, Q
        # integrate interval by interval.  P known up to 3, Q up to 4.
        # P on [k,k+1] for k>=3 needs Q on [k-1,k]; Q on [k,k+1] for k>=4 needs P on [k-1,k].
        for k in range(3, smax):
            self._advance(P, Q, k)       # P on [k,k+1] from Q on [k-1,k]
            if k >= 4:
                self._advance(Q, P, k)   # Q on [k,k+1] from P on [k-1,k]

    def _advance(self, Y, G, k):
        """Y(s) = Y(k) + int_k^s G(t-1)/(t-1) dt for s in [k,k+1] on the grid."""
        n, h = self.n, self.h
        base = k * n
        g = [G[base - n + j] / ((base - n + j) * h) for j in range(n + 1)]
        # even points: composite Simpson; odd points: Simpson to previous even + 3-pt one-step
        acc = Y[base]
        for j in range(0, n, 2):
            # one step from j to j+1 using points j, j+1, j+2
            one = h / 12.0 * (5.0 * g[j] + 8.0 * g[j + 1] - g[j + 2])
            two = h / 3.0 * (g[j] + 4.0 * g[j + 1] + g[j + 2])
            Y[base + j + 1] = acc + one
            Y[base + j + 2] = acc + two
            acc = acc + two

    # ---- evaluation by local cubic (4-point Lagrange) interpolation within a unit interval
    def _interp(self, Y, s):
        n = self.n
        if s >= self.smax:
            s = self.smax
        x = s * n
        i = int(math.floor(x))
        if i >= self.smax * n:
            return Y[self.smax * n]
        k = i // n                       # unit interval index
        lo, hi = k * n, (k + 1) * n
        i0 = i - 1
        if i0 < lo:
            i0 = lo
        if i0 + 3 > hi:
            i0 = hi - 3
        t = x - i0
        y0, y1, y2, y3 = Y[i0], Y[i0 + 1], Y[i0 + 2], Y[i0 + 3]
        return (y0 * (t - 1) * (t - 2) * (t - 3) / (-6.0)
                + y1 * t * (t - 2) * (t - 3) / 2.0
                + y2 * t * (t - 1) * (t - 3) / (-2.0)
                + y3 * t * (t - 1) * (t - 2) / 6.0)

    def F(self, s):
        if s <= 0:
            return float('inf')
        if s <= 3.0:
            return A2 / s
        if s >= self.smax:
            return 1.0 if s > self.smax + 1e-9 else self.P[-1] / s
        return self._interp(self.P, s) / s

    def f(self, s):
        if s <= 2.0:
            return 0.0
        if s <= 4.0:
            return A2 * math.log(s - 1.0) / s
        if s >= self.smax:
            return 1.0 if s > self.smax + 1e-9 else self.Q[-1] / s
        return self._interp(self.Q, s) / s


def gauss_legendre(n):
    """nodes and weights on [-1,1] (Newton on Legendre P_n)."""
    xs, ws = [], []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1.0)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        xs.append(x)
        ws.append(2.0 / ((1.0 - x * x) * dp * dp))
    return xs, ws


_GL = {}


def quad(func, a, b, n=40, pieces=1):
    """Gauss-Legendre quadrature of func on [a,b] split in equal pieces."""
    if b <= a:
        return 0.0
    if n not in _GL:
        _GL[n] = gauss_legendre(n)
    xs, ws = _GL[n]
    tot = 0.0
    w = (b - a) / pieces
    for j in range(pieces):
        lo = a + j * w
        mid, half = lo + 0.5 * w, 0.5 * w
        tot += half * sum(wi * func(mid + half * xi) for xi, wi in zip(xs, ws))
    return tot


def selfcheck():
    out = []
    S1 = LinearSieve(n=1000)
    S2 = LinearSieve(n=4000)
    out.append("自检 1：两种步长 (n=1000 与 n=4000) 的差")
    for s in [3.5, 4.0, 4.5, 5.0, 5.5, 6.0, 7.0, 8.0, 10.0, 12.0]:
        out.append("  s=%5.2f  F=%.15f  f=%.15f  |dF|=%.2e |df|=%.2e" % (
            s, S2.F(s), S2.f(s), abs(S1.F(s) - S2.F(s)), abs(S1.f(s) - S2.f(s))))
    out.append("自检 2：闭式 F(s)=(2e^g/s)(1+int_2^{s-1} log(t-1)/t dt), 3<=s<=5")
    for s in [3.5, 4.0, 4.7, 5.0]:
        cf = A2 / s * (1.0 + quad(lambda t: math.log(t - 1.0) / t, 2.0, s - 1.0, 60))
        out.append("  s=%4.2f  DDE=%.15f  closed=%.15f  diff=%.2e" % (s, S2.F(s), cf, abs(S2.F(s) - cf)))
    out.append("自检 3：闭式 f(s)=(2e^g/s)(log(s-1)+int_3^{s-1} dt/t int_2^{t-1} log(u-1)/u du), 4<=s<=6")
    for s in [4.5, 5.0, 6.0]:
        inner = lambda t: quad(lambda u: math.log(u - 1.0) / u, 2.0, t - 1.0, 40) / t
        cf = A2 / s * (math.log(s - 1.0) + quad(inner, 3.0, s - 1.0, 40))
        out.append("  s=%4.2f  DDE=%.15f  closed=%.15f  diff=%.2e" % (s, S2.f(s), cf, abs(S2.f(s) - cf)))
    out.append("自检 4：F 递减趋于 1，f 递增趋于 1，且 0 < F-1, 1-f = O(e^{-s})")
    for s in [6, 8, 10, 12, 13.9]:
        out.append("  s=%5.2f  F-1=%.3e  1-f=%.3e" % (s, S2.F(s) - 1.0, 1.0 - S2.f(s)))
    out.append("自检 5：伴随恒等式  s(F(s)-f(s)) 与 (F+f) 的积分关系：")
    out.append("       P(s)-Q(s) 满足 (P-Q)'(s) = -(P-Q)(s-1)/(s-1)；检验 s=5..9 的数值导数")
    for s in [5.3, 6.7, 8.2]:
        d = 1e-4
        lhs = ((S2.F(s + d) * (s + d) - S2.f(s + d) * (s + d)) - (S2.F(s - d) * (s - d) - S2.f(s - d) * (s - d))) / (2 * d)
        rhs = -(S2.F(s - 1) - S2.f(s - 1))
        out.append("  s=%.1f  lhs=%.10f rhs=%.10f" % (s, lhs, rhs))
    out.append("参考值: f(4)=e^g*log(3)/2=%.12f ; F(3)=2e^g/3=%.12f ; f(5)=%.12f ; F(4)=%.12f ; F(5)=%.12f ; f(6)=%.12f" % (
        EG * math.log(3) / 2, A2 / 3, S2.f(5), S2.F(4), S2.F(5), S2.f(6)))
    return "\n".join(out)


if __name__ == "__main__":
    print(selfcheck())
