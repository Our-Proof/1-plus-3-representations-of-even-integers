#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
run_grh_finite.py -- "有限 z 修正" 的 P_2 模型 (第二代模型; 与 run_grh.py 的渐近模型对照).

相对 run_grh.py 的两处改动 (均来自 finite_tables.py 的精确动态规划, 已穷举校验):
  (1) 筛主项: 用有限 z 的 beta=2 筛精确主项  F~(s;log z), f~(s;log z), 以及 nu(z) = V(z) log z/(2 C2 e^-g),
      代替渐近 F(s), f(s).  (log z <= 10 精确; 更大时偏差按 10/log z 外推.)
  (2) 余项: 用 beta-筛权的真实支集大小 N^+-(D,z) 代替 "0.405*rho(s)*D" (全部 z-光滑无平方因子数).
      变体 flat:  log z > 10 时支集密度 N/D 取 log z = 10 的值 (若密度随 z 单调下降则为保守上界);
      变体 extr:  log z > 10 时按 log z 8->10 的局部几何斜率外推 (乐观).
其余 (转换集合密度 mu_j、素数求和换积分) 仍为渐近近似 —— 未建模的有限 N 误差约 +-5% 量级.

用法: python run_grh_finite.py > out_grh_finite.txt
"""
import math
import sys
import time
from chenlib import Family, EMG, SG_MIN, weight_consts
from finite_tables import FiniteSieve

SG = SG_MIN
TWO_PI = 2.0 * math.pi
pr = print
t0 = time.time()
FS = FiniteSieve()
W01 = weight_consts(0, 1)
W12 = weight_consts(1, 2)
XI_LS = 0.65
MU_REF = 0.2455
DELTA_EDGE = 0.2
HB2 = 0.002
EXTRAP = [False]
KB = {'O': 1.0, 'O10': 10.0, 'O100': 100.0}   # 转换余项相对 '与素数同样好' 的放大倍数 K_B


def ex(x):
    return math.exp(min(x, 700.0))


def rho_w(wc, logf):
    return wc[1] * (max(logf, 3.0) - math.log(TWO_PI)) + wc[2]


def dens(s, lz, plus=True):
    which = FS.dens_p if plus else FS.dens_m
    if lz <= 10.0 or not EXTRAP[0]:
        return which(s, lz)
    v10 = which(s, 10.0)
    v8 = which(s, 8.0)
    if v10 <= 0 or v8 <= 0:
        return v10
    r = min(v10 / v8, 1.0)
    return v10 * r ** ((lz - 10.0) / 2.0)


def sup_bound_E(L, th2, u=10.5, bs=0.31, lam=0.5):
    d = (math.log(4.0 / TWO_PI) + th2 * L) / TWO_PI

    def B(a_lo, I0):
        return d * (4.0 / a_lo) * (2.0 + math.log(max(1.0, a_lo * I0 / (2.0 * DELTA_EDGE))))
    B1 = B(L / u, math.log(u * bs))
    B2 = B(L * bs, math.log(max((1.0 - 1.0 / u - bs) / bs, 1.0001)))
    return (1 - lam) * B1 * B2 * B2 / 2.0


TH2 = [0.15 + 0.005 * i for i in range(0, 165)]
S2S = (1.5, 2.0, 2.5, 3.0, 3.5, 4.0)


def G2(L, tier):
    best = (1e18, None, None)
    for s2 in S2S:
        for th2 in TH2:
            lz2 = th2 * L / s2
            if lz2 > L / 3.0:        # z2 <= y1 ~ N^{1/3} 以内
                continue
            cs = FS.nu(lz2) * EMG * s2 * FS.F(s2, lz2) / th2
            dn = dens(s2, lz2)
            x = ex((th2 - 0.5) * L)
            if tier == 'C':
                r2 = min(dn * W12[3] * sup_bound_E(L, th2) / MU_REF, XI_LS / MU_REF) * x * L * L / SG
            elif tier in KB:
                r2 = KB[tier] * dn * rho_w(W01, th2 * L) * x * L / SG
            else:
                r2 = dn * x * L / SG
            v = cs + r2
            if v < best[0]:
                best = (v, th2, s2)
    return best


TH1 = [0.25 + 0.01 * i for i in range(0, 36)] + [0.62 + 0.04 * i for i in range(0, 10)]


def tables(fam, L, th1):
    """dict (u,bs) -> (nu*f~, nu*I~, K~, dens_m)."""
    out = {}
    cap = 2.0 / th1
    for u in fam.us:
        lz = L / u
        nu = FS.nu(lz)
        ft = nu * FS.f(th1 * u, lz)
        dm = dens(th1 * u, lz, plus=False)
        lo = 1.0 / u
        bsl = sorted(set(bs for (uu, bs, a, b, c) in fam.grid if uu == u))
        accI = accK = 0.0
        b_prev = lo

        def gF(b):
            s = u * (th1 - b)
            if s <= 0:
                return cap / b
            return min(FS.F(s, lz), cap) / b

        def gK(b):
            s = u * (th1 - b)
            return dens(s, lz) / b if s > 0 else 0.0
        fprev, kprev = gF(lo), gK(lo)
        for bs in bsl:
            n = max(1, int(math.ceil((bs - b_prev) / HB2)))
            hh = (bs - b_prev) / n
            for j in range(1, n + 1):
                b = b_prev + j * hh
                fb, kb = gF(b), gK(b)
                accI += 0.5 * (fprev + fb) * hh
                accK += 0.5 * (kprev + kb) * hh
                fprev, kprev = fb, kb
            b_prev = bs
            out[(u, bs)] = (ft, nu * accI, accK, dm)
    return out


def net(fam, L, tier):
    g2, th2s, s2s = G2(L, tier)
    best = (-1e18, None)
    for th1 in TH1:
        tb = tables(fam, L, th1)
        if tier == 'C':
            rf = rho_w(W12, th1 * L)
        elif tier in KB:
            rf = rho_w(W01, th1 * L)
        else:
            rf = 1.0
        rf *= ex((th1 - 0.5) * L) * L / SG
        for (u, bs, m0, m1, m2) in fam.grid:
            ft, I, K, dm = tb[(u, bs)]
            for lam in fam.lams:
                mt = m0 + (1 - lam) * m1 + max(1 - 2 * lam, 0.0) * m2
                sp = EMG * u * (ft - lam * I)
                r1 = (dm + lam * K) * rf
                val = sp - r1 - mt * g2
                if val > best[0]:
                    best = (val, (th1, u, bs, lam, mt, sp, r1, mt * g2))
    return best[0], best[1], (g2, th2s, s2s)


def main():
    F2 = Family(R=2, us=[5.0 + 1.0 * i for i in range(0, 13)], dbs=0.02)
    tn = {'C': '保守(GRH)', 'O100': 'GRH,K_B=100', 'O10': 'GRH,K_B=10', 'O': '乐观(GRH)', 'I': '理想sqrtN'}
    TL = ('C', 'O100', 'O10', 'O', 'I')
    LS = [43.0, 50.0, 60.0, 80.0, 100.0, 125.0, 150.0, 175.0, 200.0, 222.0, 250.0, 300.0, 400.0, 600.0]
    pr("# 有限 z 修正模型.  网格: u in 5..17 步长 1; bs 步长 0.02; theta1 步长 0.01 (0.25..0.60) 及 0.62..0.98 步长 0.04")
    pr("# 校验点: F~(3, lz=6)=%.4f (渐近 1.1874)  f~(4, lz=6)=%.4f (渐近 0.9784)  支集密度 N+/D (s=2, lz=6) = %.5f (对比 0.405*rho(2)=0.1243)"
       % (FS.F(3.0, 6.0), FS.f(4.0, 6.0), FS.dens_p(2.0, 6.0)))
    for variant in ('flat', 'extr'):
        EXTRAP[0] = (variant == 'extr')
        pr("")
        pr("=" * 110)
        pr("变体 %s  (支集密度在 log z > 10 时: %s)" % (variant, "按局部斜率几何外推(乐观)" if EXTRAP[0] else "取 log z=10 的值(保守)"))
        pr("   logN  档        Net      th1*   u*   bs*   lam*  mu_tot  筛主项    R1n     转换总    (G2, th2*, s2*)   log z")
        scan = {t: {} for t in tn}
        for L in LS:
            for t in TL:
                v, p, g = net(F2, L, t)
                scan[t][L] = v
                th1, u, bs, lam, mt, sp, r1, sw = p
                pr("  %6.0f  %-12s %+8.4f  %.3f %5.1f %.3f %.3f %.4f  %7.4f %7.4f %8.4f   (%.3f, %.3f, %.1f)   %.1f"
                   % (L, tn[t], v, th1, u, bs, lam, mt, sp, r1, sw, g[0], g[1], g[2], L / u))
            sys.stdout.flush()
        for t in TL:
            vals = [scan[t][L] for L in LS]
            k = len(LS) - 1
            if vals[k] <= 0:
                pr("   %-10s: 扫描范围内 (<=600) Net 末端仍 <= 0" % tn[t])
                continue
            while k > 0 and vals[k - 1] > 0:
                k -= 1
            k05 = len(LS) - 1
            while k05 > 0 and vals[k05 - 1] > 0.05:
                k05 -= 1
            pr("   %-10s: Net>0 对扫描点 L >= %g 成立 (前一扫描点 %s);  Net>0.05 对 L >= %s"
               % (tn[t], LS[k], ("%g 为负" % LS[k - 1]) if k > 0 else "无", ("%g" % LS[k05]) if vals[k05] > 0.05 else "无"))
    pr("")
    pr("# 总用时 %.1fs" % (time.time() - t0))


def richert_finite(R, L, tier):
    """Richert 对数权 (无转换) P_R, 有限 z 版; 约束 log z = L/v >= 3."""
    from sievefun import quad
    best = (-1e18, None)
    wc = W12 if tier == 'C' else W01
    uR = 1.4
    while uR <= R + 0.81:
        lam = 1.0 / (R + 1.0 - uR)
        for v in range(int(uR) + 2, int(L / 3.0) + 1):
            lz = L / v
            nu = FS.nu(lz)
            th = 0.20
            while th <= 0.701:
                if 1.0 / uR < th - 1e-9:
                    lo, hi = 1.0 / v, 1.0 / uR
                    I = quad(lambda b: FS.F(v * (th - b), lz) * (1.0 - uR * b) / b, lo, hi, 16, pieces=3)
                    K = quad(lambda b: dens(v * (th - b), lz) * (1.0 - uR * b) / b, lo, hi, 16, pieces=3)
                    M = nu * EMG * v * (FS.f(th * v, lz) - lam * I)
                    rf = (rho_w(wc, th * L) if tier != 'I' else 1.0) * ex((th - 0.5) * L) * L / SG
                    val = M - (dens(th * v, lz, plus=False) + lam * K) * rf
                    if val > best[0]:
                        best = (val, (th, uR, v, M))
                th += 0.02
        uR += 0.2
    return best


def ladder():
    EXTRAP[0] = False
    pr("")
    pr("=" * 110)
    pr("退路阶梯 (有限 z 模型, 支集密度 flat 变体):")
    pr(" (a) Richert 对数权, 无转换, P_R:  Net (单位 SG N/log^2 N) 及最优 (theta, u_R, v)")
    for R in (2, 3, 4, 5):
        for L in (43.0, 50.0, 60.0, 80.0, 100.0):
            row = "   R=%d logN=%4.0f:" % (R, L)
            for t in ('C', 'O', 'I'):
                v, p = richert_finite(R, L, t)
                row += "  %s %+7.3f (th=%.2f,uR=%.1f,v=%d)" % (t, v, p[0], p[1], p[2])
            pr(row)
        sys.stdout.flush()
    pr(" (b) P_3 带转换 (推广族 R=3):")
    F3 = Family(R=3, us=[5.0 + 1.0 * i for i in range(0, 13)], dbs=0.02)
    for L in (43.0, 50.0, 60.0):
        for t in ('C', 'O100', 'O10', 'O'):
            v, p, g = net(F3, L, t)
            th1, u, bs, lam, mt, sp, r1, sw = p
            pr("   logN=%4.0f %-12s Net=%+7.3f  th1*=%.2f u*=%.0f bs*=%.2f lam*=%.3f 筛主项 %.3f R1n %.3f 转换 %.3f (G2=%.2f, th2*=%.3f)"
               % (L, t, v, th1, u, bs, lam, sp, r1, sw, g[0], g[1]))


if __name__ == "__main__":
    main()
    ladder()
    pr("# 总用时(含阶梯) %.1fs" % (time.time() - t0))
