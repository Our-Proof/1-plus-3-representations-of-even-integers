#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
run_grh.py -- 有限 N 模型: 主项泛函 (chenlib.Family) 减去筛余项模型, 对参数全局优化.
              给出 theta_eff(N)、各档净余量 Net(log N)、P_2 / P_3 / Richert P_R 的最低可达 log N.

余项模型 (详见 REPORT.md 第 3 节; 归一单位 SG*W(1)*N/log N, L = log N, SG = 1.3203 取最坏情形):
  普通筛:  R1n = kappa1 * rel1 * N^{th1-1/2} * L / SG
           kappa1 = 0.405*( rho(th1*u) + lam * int_{1/u}^{bs} rho(u(th1-b)) db/b )   (实际用到的模的密度)
  转换筛:  R2n = mu_tot * r2(th2, s2),  总转换代价 = mu_tot * G2,  G2 = min_{th2,s2} [ e^{-g} s2 F(s2)/th2 + r2 ].
  档位:
   C  (保守, GRH 可证型): rel1 = rho_w(N^th1), w = x(1-x)^2;  r2 = min(稀疏-逐特征上确界, 大筛型平坦) (见下)
   O  (乐观, GRH):        rel1 = rho_w, w = (1-x);  r2 = 0.405*rho(s2)*rho_w(N^th2)*N^{th2-1/2}*L/SG  (三素数积与素数同样好)
   I  (理想 sqrt N):      rel1 = rel2 = 1 (每个本原特征的相对误差恰为 N^{-1/2}, 无任何对数)
   Mo (Montgomery 型):    每个模 d 的误差 = sqrt(N/d)·(主项相对归一): R1n = 2 kappa1 N^{(th1-1)/2} L/SG, 转换类似.
用法:  python run_grh.py > out_grh.txt
"""
import math
import sys
import time
from chenlib import Family, S, RHO, EMG, Csw, SG_MIN, weight_consts, quad

SG = SG_MIN
TWO_PI = 2.0 * math.pi
pr = print
t0 = time.time()


def ex(x):
    return math.exp(min(x, 700.0))

W01 = weight_consts(0, 1)    # (W1, A0, A1, A0sw)
W12 = weight_consts(1, 2)

TH1 = [0.25 + 0.005 * i for i in range(0, 71)] + [0.62 + 0.02 * i for i in range(0, 18)]
TH2 = [0.12 + 0.0025 * i for i in range(0, 345)]
S2S = (3.0, 3.25, 3.5, 4.0)
XI_LS = 0.65          # 大筛型(非稀疏)转换余项常数, 对应 mu_tot = 0.2455 (陈氏原集合带 1/2 权); 见 REPORT 3.4
MU_REF = 0.2455
DELTA_EDGE = 0.2      # 素变量区间端点光滑化的对数宽度


def rho_w(wc, logf):
    return wc[1] * (logf - math.log(TWO_PI)) + wc[2]


def sup_bound_E(L, th2, u=10.5, bs=0.31, lam=0.5):
    """保守档: 三素数和逐特征上确界 (除以 sqrt(N) W(1)) 的乘积因子 E = (1-lam) B1 B2^2/2 + ... (参考参数)."""
    dens = (math.log(4.0 / TWO_PI) + th2 * L) / TWO_PI

    def B(a_lo, I0):
        return dens * (4.0 / a_lo) * (2.0 + math.log(max(1.0, a_lo * I0 / (2.0 * DELTA_EDGE))))
    B1 = B(L / u, math.log(u * bs))
    B2 = B(L * bs, math.log(max((1.0 - 1.0 / u - bs) / bs, 1.0001)))
    return (1 - lam) * B1 * B2 * B2 / 2.0, B1, B2


def G2(L, tier):
    """有效转换因子 G2 = min_{th2,s2} [Csw(s2)/th2 + r2(th2,s2)]; 返回 (G2, th2*, s2*)."""
    best = (1e18, None, None)
    for s2 in S2S:
        cs = Csw(s2)
        k2 = 0.405 * RHO(s2)
        for th2 in TH2:
            x = ex((th2 - 0.5) * L)
            if tier == 'C':
                E, _, _ = sup_bound_E(L, th2)
                sparse = k2 * W12[3] * E / MU_REF * x * L * L / SG
                flat = XI_LS / MU_REF * x * L * L / SG
                r2 = min(sparse, flat)
            elif tier == 'O':
                r2 = k2 * rho_w(W01, th2 * L) * x * L / SG
            elif tier == 'I':
                r2 = k2 * 1.0 * x * L / SG
            elif tier == 'Mo':
                r2 = 2.0 * k2 * math.exp((th2 - 1.0) * L / 2.0) * L / SG
            else:
                raise ValueError
            v = cs / th2 + r2
            if v < best[0]:
                best = (v, th2, s2)
    return best


def r1_factor(L, th1, tier):
    """R1n / kappa1."""
    if tier == 'C':
        return rho_w(W12, th1 * L) * ex((th1 - 0.5) * L) * L / SG
    if tier == 'O':
        return rho_w(W01, th1 * L) * ex((th1 - 0.5) * L) * L / SG
    if tier == 'I':
        return ex((th1 - 0.5) * L) * L / SG
    if tier == 'Mo':
        return 2.0 * math.exp((th1 - 1.0) * L / 2.0) * L / SG
    raise ValueError


def net(fam, L, tier, bonus=0.0):
    """max Net 及最优参数."""
    g2, th2s, s2s = G2(L, tier)
    best = (-1e18, None)
    lams = fam.lams
    for th1 in TH1:
        tb = fam.tables(th1)
        rf = r1_factor(L, th1, tier)
        for (u, bs, m0, m1, m2) in fam.grid:
            ft, I, K = tb[(u, bs)]
            rl = RHO(th1 * u)
            for lam in lams:
                mt = m0 + (1 - lam) * m1 + max(1 - 2 * lam, 0.0) * m2
                sp = EMG * u * (ft - lam * I)
                k1 = 0.405 * (rl + lam * K)
                val = sp - k1 * rf - mt * g2
                if val > best[0]:
                    best = (val, (th1, u, bs, lam, mt, sp, k1 * rf, mt * g2))
    return best[0] + bonus, best[1], (g2, th2s, s2s)


SCAN = [40.0, 43.0, 50.0, 60.0, 80.0, 100.0, 125.0, 150.0, 175.0, 200.0, 222.0, 250.0, 300.0, 350.0, 400.0,
        450.0, 500.0, 600.0, 800.0, 1000.0, 1500.0, 2500.0]


def threshold(fam, tier, bonus=0.0, need=0.0, lo=None, hi=None, cache=None):
    """最小 L0 使得扫描网格上 L >= L0 处 Net 均 > need (取最后一次由负转正处, 再二分细化)."""
    cache = cache if cache is not None else {}

    def f(L):
        if L not in cache:
            cache[L] = net(fam, L, tier)[0]
        return cache[L] + bonus - need
    vals = [f(L) for L in SCAN]
    if vals[-1] <= 0:
        return float('inf')
    k = len(SCAN) - 1
    while k > 0 and vals[k - 1] > 0:
        k -= 1
    if k == 0:
        return SCAN[0]
    lo, hi = SCAN[k - 1], SCAN[k]
    for _ in range(5):
        mid = 0.5 * (lo + hi)
        if f(mid) > 0:
            hi = mid
        else:
            lo = mid
    return hi


def theta_eff_fixed(L, tier, eta=0.05):
    """固定预算 eta 的 theta_eff: 普通筛 (陈氏参考参数 u=10.5, bs=0.31, lam=1/2) 与转换筛 (s2=3, mu=0.357)."""
    u, bs, lam = 10.5, 0.31, 0.5
    lo, hi = 0.05, 0.999
    for _ in range(40):
        mid = 0.5 * (lo + hi)
        K = quad(lambda b: RHO(u * (mid - b)) / b, 1.0 / u, bs, 24, pieces=6)
        k1 = 0.405 * (RHO(mid * u) + lam * K)
        if k1 * r1_factor(L, mid, tier) > eta:
            hi = mid
        else:
            lo = mid
    th1 = 0.5 * (lo + hi)
    mu = 0.357
    k2 = 0.405 * RHO(3.0)
    lo, hi = 0.05, 0.999
    for _ in range(40):
        mid = 0.5 * (lo + hi)
        x = ex((mid - 0.5) * L)
        if tier == 'C':
            E, _, _ = sup_bound_E(L, mid)
            r2 = min(k2 * W12[3] * E / MU_REF, XI_LS / MU_REF) * x * L * L / SG
        elif tier == 'O':
            r2 = k2 * rho_w(W01, mid * L) * x * L / SG
        elif tier == 'I':
            r2 = k2 * x * L / SG
        else:
            r2 = 2.0 * k2 * math.exp((mid - 1.0) * L / 2.0) * L / SG
        if mu * r2 > eta:
            hi = mid
        else:
            lo = mid
    return th1, 0.5 * (lo + hi)


# ------------------------------------------------------------------ Richert weights (no switching)
def richert_tables(R):
    """返回列表 (theta, uR, v, M, kappa): M = e^{-g} v [ f(th v) - lam int_{1/v}^{1/uR} F(v(th-b))(1-uR b) db/b ]."""
    out = []
    ths = [0.16 + 0.01 * i for i in range(0, 45)] + [0.62 + 0.04 * i for i in range(0, 9)]
    for iu in range(0, int((R + 0.8 - 1.2) / 0.2) + 1):
        uR = 1.2 + 0.2 * iu
        lam = 1.0 / (R + 1.0 - uR)
        for v in [uR + 0.5] + [float(k) for k in range(3, 25) if k > uR + 0.6] + [28.0, 34.0]:
            for th in ths:
                if 1.0 / uR >= th - 1e-9:
                    continue
                fv = S.f(th * v)
                if fv <= 0:
                    continue
                lo, hi = 1.0 / v, 1.0 / uR
                gI = lambda b: S.F(v * (th - b)) * (1.0 - uR * b) / b
                gK = lambda b: RHO(v * (th - b)) * (1.0 - uR * b) / b
                I = quad(gI, lo, hi, 24, pieces=3)
                K = quad(gK, lo, hi, 24, pieces=3)
                M = EMG * v * (fv - lam * I)
                kap = 0.405 * (RHO(th * v) + lam * K)
                out.append((th, uR, v, M, kap))
    return out


def richert_theta_min(tab):
    ok = [t for t in tab if t[3] > 0]
    return min(ok, key=lambda t: t[0]) if ok else None


def richert_net(tab, L, tier):
    best = (-1e18, None)
    for (th, uR, v, M, kap) in tab:
        val = M - kap * r1_factor(L, th, tier)
        if val > best[0]:
            best = (val, (th, uR, v, M))
    return best


# ------------------------------------------------------------------ main
def main():
    LS = [43.0, 50.0, 60.0, 80.0, 100.0, 150.0, 222.0, 300.0, 400.0, 600.0, 1000.0]
    LS2 = [43.0, 60.0, 100.0, 222.0, 300.0, 400.0, 600.0, 1000.0]
    tiers = ['C', 'O', 'I', 'Mo']
    tname = {'C': '保守(GRH)', 'O': '乐观(GRH)', 'I': '理想sqrtN', 'Mo': 'Montgomery'}

    pr("# 光滑权常数: w=(1-x): A0=%.4f A1=%.4f ;  w=x(1-x)^2: A0=%.4f A1=%.4f A0sw=%.4f" % (W01[1], W01[2], W12[1], W12[2], W12[3]))
    pr("# rho_w(f) = A0 log(f/2pi) + A1 :  f=e^15: %.1f (w01) %.1f (w12);  f=e^100: %.1f / %.1f"
       % (rho_w(W01, 15), rho_w(W12, 15), rho_w(W01, 100), rho_w(W12, 100)))
    pr("")
    pr("=" * 100)
    pr("1. 固定预算 (每项余项 = 0.05 SG N/log^2 N) 的 theta_eff(N):  theta1 普通筛 / theta2 转换筛;  K = (1/2 - theta) log N")
    pr("   logN |  保守: th1   th2   (K1, K2)    |  乐观: th1   th2   (K1, K2)    |  理想: th1   th2    | Montgomery: th1   th2")
    for L in LS:
        row = "  %6.0f |" % L
        for t in tiers:
            a, b = theta_eff_fixed(L, t)
            if t in ('C', 'O'):
                row += "  %.3f %.3f (%4.1f,%5.1f)   |" % (a, b, (0.5 - a) * L, (0.5 - b) * L)
            else:
                row += "  %.3f %.3f   |" % (a, b)
        pr(row)
    pr("   保守档的转换逐特征上确界因子 (参考参数): ", end="")
    for L in (43.0, 100.0, 222.0):
        E, B1, B2 = sup_bound_E(L, 0.4)
        pr("L=%g: B1=%.1f B2=%.1f E=%.1f, 稀疏Xi=%.2f vs 大筛平坦 %.2f;  " % (L, B1, B2, E, 0.405 * RHO(3.0) * W12[3] * E, XI_LS), end="")
    pr("")
    pr("")
    pr("=" * 100)
    pr("2. P_2 (陈氏型, 推广族全优化): 净余量 Net(log N) = 主项 - 普通余项 - 转换(主+余);  单位 SG N/log^2 N")
    F2 = Family(R=2)
    pr("   logN  档        Net      th1*   u*   bs*   lam*  mu_tot  筛主项   R1n     转换总    (G2, th2*, s2*)")
    for L in LS2:
        for t in tiers:
            v, p, g = net(F2, L, t)
            th1, u, bs, lam, mt, sp, r1, sw = p
            pr("  %6.0f  %-10s %+8.4f  %.3f %5.1f %.3f %.3f %.4f  %7.4f %7.4f %8.4f   (%.3f, %.4f, %.2f)"
               % (L, tname[t], v, th1, u, bs, lam, mt, sp, r1, sw, g[0], g[1], g[2]))
    pr("")
    pr("   P_2 最低可达 log N (Net>0)  与 留 0.05 安全余量 (Net>0.05) 以及 加上 Wu(2008) 型改进权的粗略加成 +0.065 (见 REPORT 2.5):")
    thr = {}
    for t in tiers:
        ch = {}
        a = threshold(F2, t, cache=ch)
        b = threshold(F2, t, need=0.05, cache=ch)
        c = threshold(F2, t, bonus=0.065, cache=ch)
        thr[t] = (a, b, c)
        pr("       [扫描 %s] " % tname[t] + " ".join("%g:%+.3f" % (L, ch[L]) for L in SCAN))
        pr("     %-10s  L*(Net>0) = %7.1f    L*(Net>0.05) = %7.1f    L*(Net>0, +0.065) = %7.1f" % (tname[t], a, b, c))
    pr("")
    pr("=" * 100)
    pr("3. P_3 (同一推广族, R=3, 带转换): 净余量")
    F3 = Family(R=3)
    for L in (43.0, 50.0, 60.0, 80.0, 100.0):
        for t in tiers:
            v, p, g = net(F3, L, t)
            th1, u, bs, lam, mt, sp, r1, sw = p
            pr("  %6.0f  %-10s %+8.4f  th1*=%.3f u*=%4.1f bs*=%.3f lam*=%.3f  筛主项 %.4f R1n %.4f 转换 %.4f (G2=%.3f th2*=%.4f)"
               % (L, tname[t], v, th1, u, bs, lam, sp, r1, sw, g[0], g[1]))
    for t in tiers:
        ch = {}
        a = threshold(F3, t, cache=ch)
        b = threshold(F3, t, need=0.05, cache=ch)
        pr("     P_3(转换) %-10s  L*(Net>0) = %7.1f   L*(Net>0.05) = %7.1f   (扫描下端 40; 即 '<=40')" % (tname[t], a, b))
    pr("")
    pr("=" * 100)
    pr("4. Richert 对数权 (无转换) 的 P_R:  渐近 theta_min 与有限 N 净余量")
    for R in (2, 3, 4, 5, 6):
        tab = richert_tables(R)
        tm = richert_theta_min(tab)
        LamR = R + 1 - math.log(4.0 / (1.0 + 3.0 ** (-R))) / math.log(3.0)
        if tm is None:
            pr("   R=%d: 网格内 (theta<=0.94) 无正余量;  Richert 闭式 Lambda_R=%.4f -> theta > %.4f" % (R, LamR, 1.0 / LamR))
            continue
        pr("   R=%d: 网格 theta_min ~ %.2f (uR=%.1f, v=%.0f);  Richert 闭式 Lambda_R = %.4f -> theta > %.4f"
           % (R, tm[0], tm[1], tm[2], LamR, 1.0 / LamR))
        for L in (43.0, 50.0, 60.0, 80.0, 100.0, 150.0, 222.0):
            row = "      logN=%5.0f:" % L
            for t in tiers:
                v, p = richert_net(tab, L, t)
                row += "  %s %+7.3f (th=%.2f)" % (tname[t], v, p[0])
            pr(row)
        for t in tiers:
            lo, hi = 20.0, 5000.0
            f = lambda L: richert_net(tab, L, t)[0]
            if f(hi) <= 0:
                pr("      %-10s L* = inf" % tname[t])
                continue
            if f(lo) > 0:
                pr("      %-10s L* <= 20" % tname[t])
                continue
            for _ in range(14):
                mid = math.sqrt(lo * hi)
                if f(mid) > 0:
                    hi = mid
                else:
                    lo = mid
            pr("      %-10s L*(Net>0) = %.1f" % (tname[t], hi))
    pr("")
    pr("# 总用时 %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
