#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
finite_tables.py -- 有限 z 的 beta=2 筛: 主项 V^+-(D,z) 与支集大小 N^+-(D,z) 的精确动态规划表,
                    供 run_grh_finite.py 使用; 并含穷举校验.

递推 (加入素数 p 作为最大素因子; g(p)=1/(p-1), p>=3):
   V^-(D,p+) = V^-(D,p) - g(p) V^+(D/p,p)          N^-(D,p+) = N^-(D,p) + N^+(D/p,p)
   V^+(D,p+) = V^+(D,p) - [p^3<D] g(p) V^-(D/p,p)  N^+(D,p+) = N^+(D,p) + [p^3<D] N^-(D/p,p)
log D 网格步长 h; D/p 向下取整 (得到的仍是合法的组合筛, 只是截断略严).

class FiniteSieve:  F(s,lz), f(s,lz) = V^+-(z^s,z)/V(z);  dens_p(s,lz), dens_m(s,lz) = N^+-(z^s,z)/z^s;
                    nu(lz) = V(z) log z / (2 C2 e^{-gamma}).
   lz = log z 在 [3,10] 内对 1/lz 线性插值; lz > 10 时偏差按 10/lz 外推到渐近值; lz < 3 取 lz = 3.
用法: python finite_tables.py        (运行穷举校验并打印若干值)
"""
import math
import itertools
from sievefun import LinearSieve, EG

H = 0.01
SMAX = 9.0
LZS = [3.0 + 0.5 * i for i in range(0, 15)]      # 3.0 .. 10.0
C2x2 = 1.3203236316937391


def primes_upto(n):
    sv = bytearray([1]) * (n + 1)
    sv[0:2] = b'\x00\x00'
    for i in range(2, int(n ** 0.5) + 1):
        if sv[i]:
            sv[i * i::i] = bytearray(len(sv[i * i::i]))
    return [i for i in range(n + 1) if sv[i]]


def dp(lzs=LZS, h=H, smax=SMAX):
    zmax = math.exp(max(lzs))
    ps = [p for p in primes_upto(int(zmax) + 1) if p > 2]
    nD = int(smax * max(lzs) / h) + 2
    Vp, Vm = [1.0] * nD, [1.0] * nD
    Np, Nm = [1.0] * nD, [1.0] * nD
    out = {}
    targets = sorted(lzs)
    ti = 0
    Vz = 1.0
    for p in ps + [None]:
        while ti < len(targets) and (p is None or p >= math.exp(targets[ti])):
            lz = targets[ti]
            n = min(nD, int(smax * lz / h) + 2)
            out[lz] = (Vz, [v / Vz for v in Vp[:n]], [v / Vz for v in Vm[:n]],
                       [Np[i] * math.exp(-i * h) for i in range(n)], [Nm[i] * math.exp(-i * h) for i in range(n)])
            ti += 1
        if p is None or ti >= len(targets):
            break
        lp = math.log(p)
        g = 1.0 / (p - 1.0)
        sh = int(math.ceil(lp / h - 1e-12))
        st = max(int(math.floor(3.0 * lp / h)) + 1, sh)
        newm = Vm[:sh] + [a - g * b for a, b in zip(Vm[sh:], Vp)]
        newp = Vp[:st] + [a - g * b for a, b in zip(Vp[st:], Vm[st - sh:])]
        newNm = Nm[:sh] + [a + b for a, b in zip(Nm[sh:], Np)]
        newNp = Np[:st] + [a + b for a, b in zip(Np[st:], Nm[st - sh:])]
        Vm, Vp, Nm, Np = newm, newp, newNm, newNp
        Vz *= (1.0 - g)
    return out


class FiniteSieve:
    def __init__(self):
        self.tab = dp()
        self.S = LinearSieve(n=1000, smax=14)
        self.lzs = LZS

    def _at(self, lz, s, which):
        Vz, Fp, Fm, Dp, Dm = self.tab[lz]
        arr = (Fp, Fm, Dp, Dm)[which]
        x = s * lz / H
        i = int(x)
        if i >= len(arr) - 1:
            if which == 0 or which == 1:
                return 1.0
            return arr[-1] * math.exp(-(x - (len(arr) - 1)) * H)
        if i < 0:
            i, x = 0, 0.0
        t = x - i
        return arr[i] * (1 - t) + arr[i + 1] * t

    def _interp(self, s, lz, which, asym):
        if lz <= self.lzs[0]:
            return self._at(self.lzs[0], s, which)
        if lz >= self.lzs[-1]:
            v10 = self._at(self.lzs[-1], s, which)
            if asym is None:
                return v10
            return asym + (v10 - asym) * (self.lzs[-1] / lz)
        k = int((lz - self.lzs[0]) / 0.5)
        k = min(k, len(self.lzs) - 2)
        a, b = self.lzs[k], self.lzs[k + 1]
        t = (1.0 / a - 1.0 / lz) / (1.0 / a - 1.0 / b)
        return self._at(a, s, which) * (1 - t) + self._at(b, s, which) * t

    def F(self, s, lz):
        if s <= 0:
            return float('inf')
        return self._interp(s, lz, 0, self.S.F(s) if s < 14 else 1.0)

    def f(self, s, lz):
        return self._interp(s, lz, 1, self.S.f(s) if s < 14 else 1.0)

    def dens_p(self, s, lz):
        if s <= 0:
            return 0.0
        return self._interp(s, lz, 2, None)

    def dens_m(self, s, lz):
        if s <= 0:
            return 0.0
        return self._interp(s, lz, 3, None)

    def nu(self, lz):
        if lz >= self.lzs[-1]:
            v = self.tab[self.lzs[-1]][0] * self.lzs[-1] / (C2x2 / EG)
            return 1.0 + (v - 1.0) * (self.lzs[-1] / lz)
        lz = max(lz, self.lzs[0])
        k = min(int((lz - self.lzs[0]) / 0.5), len(self.lzs) - 2)
        a, b = self.lzs[k], self.lzs[k + 1]
        va = self.tab[a][0] * a / (C2x2 / EG)
        vb = self.tab[b][0] * b / (C2x2 / EG)
        t = (lz - a) / (b - a)
        return va * (1 - t) + vb * t


def brute(z, logD):
    """穷举: 直接按定义枚举 d | P(z), 计算 V^+-, N^+- (精确截断, 无网格取整)."""
    ps = [p for p in primes_upto(int(z)) if 2 < p < z]
    ps.sort(reverse=True)
    res = {'Vp': 0.0, 'Vm': 0.0, 'Np': 0, 'Nm': 0}

    def rec(start, m, logprod, gprod, okp, okm):
        # current d has m primes (indices < start chosen in decreasing order)
        sign = -1.0 if m % 2 else 1.0
        if okp:
            res['Vp'] += sign * gprod
            res['Np'] += 1
        if okm:
            res['Vm'] += sign * gprod
            res['Nm'] += 1
        if not (okp or okm):
            return
        for j in range(start, len(ps)):
            p = ps[j]
            lp = math.log(p)
            mm = m + 1
            cond = (logprod + 3.0 * lp < logD)
            nokp = okp and (cond if mm % 2 == 1 else True)
            nokm = okm and (cond if mm % 2 == 0 else True)
            if nokp or nokm:
                rec(j + 1, mm, logprod + lp, gprod / (p - 1.0), nokp, nokm)
    rec(0, 0, 0.0, 1.0, True, True)
    V = 1.0
    for p in ps:
        V *= 1.0 - 1.0 / (p - 1.0)
    return res['Vp'] / V, res['Vm'] / V, res['Np'], res['Nm'], V


if __name__ == "__main__":
    import time
    t0 = time.time()
    FS = FiniteSieve()
    print("DP 用时 %.1fs" % (time.time() - t0))
    print("穷举校验 (精确截断) 对 DP (网格 h=%.3f, D/p 向下取整):" % H)
    for lz, s in ((3.0, 2.0), (3.0, 3.0), (3.0, 4.0), (4.0, 2.0), (4.0, 3.0), (4.0, 4.0), (5.0, 1.5), (5.0, 2.0), (5.0, 3.0)):
        z = math.exp(lz)
        bp, bm, np_, nm_, V = brute(z, s * lz)
        print("  lz=%.1f s=%.1f: 穷举 V+/V=%.5f V-/V=%.5f N+=%d N-=%d | DP V+/V=%.5f V-/V=%.5f N+=%.0f N-=%.0f | 渐近 F=%.5f f=%.5f"
              % (lz, s, bp, bm, np_, nm_, FS._at(lz, s, 0), FS._at(lz, s, 1),
                 FS._at(lz, s, 2) * math.exp(s * lz), FS._at(lz, s, 3) * math.exp(s * lz), FS.S.F(s), FS.S.f(s)))
    print("nu(lz) = V(z) log z/(2 C2 e^-g): " + "  ".join("%.1f:%.4f" % (lz, FS.nu(lz)) for lz in (3, 4, 5, 6, 8, 10, 15, 21)))
    print("支集密度 N+/D 对 0.405*rho(s):  (lz=6)  " + "  ".join("s=%.1f: %.4f" % (s, FS.dens_p(s, 6.0)) for s in (1, 1.5, 2, 3, 4, 5)))
    print("                               (lz=10) " + "  ".join("s=%.1f: %.4f" % (s, FS.dens_p(s, 10.0)) for s in (1, 1.5, 2, 3, 4, 5)))
    print("F(s, lz) 外推示例 lz=21 (L=222,u=10.5):  " + "  ".join("s=%.1f: %.4f (渐近 %.4f)" % (s, FS.F(s, 21.0), FS.S.F(s)) for s in (1.5, 2, 3, 4)))
