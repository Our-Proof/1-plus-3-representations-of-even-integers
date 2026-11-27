#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
chen_main.py -- 陈氏型主项泛函作为分布水平 (theta1, theta2) 的函数；theta_min。

记号（详见 REPORT.md 第 2 节）:
  A = {N-p}, z = N^{1/u}, y = N^{1/3},
  B = {N - p1 p2 p3 : z <= p1 < y <= p2 <= p3}.
  #{p : N-p = P2} >= S(A,z) - (1/2) sum_{z<=q<y} S(A_q,z) - (1/2) S(B,y) - (小项).
  普通筛水平 D1 = N^theta1，转换筛水平 D2 = N^theta2, 转换筛筛到 z2 = D2^{1/s2}.

以 SG*N/log^2 N 为单位 (SG = 2*C2*prod_{p|N,p>2}(p-1)/(p-2)，注意比陈景润的 C_N 大一倍):
  M(theta1,theta2;u,s2) = e^{-g} u [ f(theta1 u) - (1/2) int_{1/u}^{1/3} F(u(theta1-b)) db/b ]
                          - c(u) e^{-g} s2 F(s2) / (2 theta2),
  c(u) = int_{1/u}^{1/3} log(2-3b) / (b(1-b)) db.
  (s2 <= 3 时末项 = c(u)/theta2.)
陈景润原文数值:  2 * 筛部分(u=10,theta=1/2) = 2.6408..., 2*c(10) /(1/2) = 3.9404..., 差的一半 0.67.

用法:  python chen_main.py  > out_chen_main.txt
"""
import math
import sys
from sievefun import LinearSieve, quad, EG, EULER_GAMMA

S = LinearSieve(n=2000, smax=18)
EMG = 1.0 / EG


def c_sw(u, v=3.0):
    """转换集合 B 的相对大小: |B| ~ c * N / log N."""
    return quad(lambda b: math.log(2.0 - 3.0 * b) / (b * (1.0 - b)), 1.0 / u, 1.0 / v, 40, pieces=6)


def I_q(theta1, u, cap=None):
    """int_{1/u}^{1/3} Fc(u(theta1 - b)) db/b ,  Fc = min(F, cap)  (cap 仅在 theta1 靠近或低于 1/3 时起作用).
    cap 的含义: 对 q 接近或超过 D1 的项, 改用"转换"上界 (见 REPORT 2.3), 归一后约为 2/theta."""
    if cap is None:
        cap = 2.0 / theta1
    lo, hi = 1.0 / u, 1.0 / 3.0
    if hi <= lo:
        return 0.0

    def g(b):
        s = u * (theta1 - b)
        if s <= 0:
            return cap / b
        return min(S.F(s), cap) / b

    # breakpoints: kinks of F at s = 3,5,7,...; cap crossing s = 2e^g/cap ; s = 0
    pts = {lo, hi}
    for sk in (3.0, 5.0, 7.0, 9.0, 2.0 * EG / cap, 0.0, 1.0, 2.0, 4.0, 6.0):
        b = theta1 - sk / u
        if lo < b < hi:
            pts.add(b)
    pts = sorted(pts)
    tot = 0.0
    for a, b in zip(pts[:-1], pts[1:]):
        tot += quad(g, a, b, 24, pieces=2)
    return tot


def sieve_part(theta1, u):
    return EMG * u * (S.f(theta1 * u) - 0.5 * I_q(theta1, u))


def switch_part(theta2, u, s2=3.0):
    return c_sw(u) * EMG * s2 * S.F(s2) / (2.0 * theta2)


def M(theta1, theta2, u, s2=3.0):
    return sieve_part(theta1, u) - switch_part(theta2, u, s2)


def best_u(theta1, theta2, ulo=3.5, uhi=17.0, step=0.05):
    best = (-1e9, None)
    u = ulo
    while u <= uhi + 1e-9:
        m = M(theta1, theta2, u)
        if m > best[0]:
            best = (m, u)
        u += step
    return best


def theta_min_fixed_u(u, lo=0.34, hi=0.60):
    fl = M(lo, lo, u)
    fh = M(hi, hi, u)
    if fl > 0:
        return lo
    if fh < 0:
        return float('nan')
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        if M(mid, mid, u) > 0:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def theta_min_opt(lo=0.30, hi=0.60, ratio=None, theta2_fixed=None, theta1_fixed=None):
    """对 u 取最优后使 M>0 的最小 theta.  ratio: theta2 = theta1 - ratio (差).
       theta2_fixed: 固定 theta2 求最小 theta1;  theta1_fixed: 固定 theta1 求最小 theta2."""
    def val(t):
        if theta2_fixed is not None:
            return best_u(t, theta2_fixed, step=0.1)[0]
        if theta1_fixed is not None:
            return best_u(theta1_fixed, t, step=0.1)[0]
        return best_u(t, t - (ratio or 0.0), step=0.1)[0]
    if val(hi) < 0:
        return float('nan')
    if val(lo) > 0:
        return lo
    for _ in range(30):
        mid = 0.5 * (lo + hi)
        if val(mid) > 0:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def main():
    pr = lambda *a: print(*a)
    pr("=" * 78)
    pr("A. 校验: 与文献数值对照 (单位: 陈景润的 C_N N/log^2 N = 我方单位的 2 倍)")
    sp10 = sieve_part(0.5, 10.0)
    c10 = c_sw(10.0)
    pr("  陈景润原版 u=10, theta=1/2: 2*筛部分 = %.5f (陈: 2.6408),  转换上界系数 8c = %.5f (陈: 3.9404),  常数 = %.5f (陈: 0.67; Halberstam-Richert: 0.689)"
       % (2 * sp10, 8 * c10, 2 * sp10 - 2 * c10 / 0.5))
    sp8 = sieve_part(0.5, 8.0)
    c8 = c_sw(8.0)
    pr("  Nathanson 版 u=8, theta=1/2: 筛部分/(e^-g u) = f(4) - (1/2)I = %.6f; 闭式 (e^g/4)(2log3-log6) = %.6f"
       % (sp8 / (EMG * 8), EG / 4 * (2 * math.log(3) - math.log(6))))
    pr("     c(8) = %.6f ;  归一余量 (e^g/4)(2log3 - log6 - c) = %.6f ; f(4) = %.6f ; 我方单位 M = %.6f"
       % (c8, EG / 4 * (2 * math.log(3) - math.log(6) - c8), S.f(4.0), M(0.5, 0.5, 8.0)))
    pr("")
    pr("=" * 78)
    pr("B. 余量 M(theta,theta;u) 作为 theta 的函数 (单位 SG*N/log^2 N; SG >= 1.3203)")
    pr("   列: Nathanson u=8 | 陈 u=10 | 对 u 最优 (u*) | 相对余量 M/(e^-g u* f(theta u*))")
    pr("  theta   M(u=8)     M(u=10)    M(u*)      u*     rel")
    for i in range(0, 33):
        th = 0.34 + 0.005 * i
        m8, m10 = M(th, th, 8.0), M(th, th, 10.0)
        mb, ub = best_u(th, th)
        rel = mb / (EMG * ub * S.f(th * ub)) if S.f(th * ub) > 0 else float('nan')
        pr("  %.3f  %+9.5f  %+9.5f  %+9.5f  %5.2f  %+7.4f" % (th, m8, m10, mb, ub, rel))
    pr("")
    t8 = theta_min_fixed_u(8.0)
    t10 = theta_min_fixed_u(10.0)
    topt = theta_min_opt()
    pr("  theta_min (theta1=theta2):  Nathanson u=8: %.5f ;  陈 u=10: %.5f ;  u 最优: %.5f"
       % (t8, t10, topt))
    mb, ub = best_u(0.5, 0.5)
    pr("  theta=1/2 处 u 最优: M=%.5f (陈氏单位 %.5f), u*=%.2f" % (mb, 2 * mb, ub))
    # derivative
    h = 0.005
    for th in (0.40, 0.42, 0.45, 0.50):
        d = (best_u(th + h, th + h, step=0.1)[0] - best_u(th - h, th - h, step=0.1)[0]) / (2 * h)
        pr("  dM*/dtheta at theta=%.2f : %.3f" % (th, d))
    pr("")
    pr("=" * 78)
    pr("C. 二维表: max_u M(theta1, theta2; u)  (行 theta1 普通筛, 列 theta2 转换筛)")
    t2s = [0.25, 0.30, 0.35, 0.40, 0.45, 0.50, 0.60, 0.75, 1.00]
    pr("  th1\\th2 " + "".join("%9.2f" % t for t in t2s))
    for i in range(0, 15):
        t1 = 0.30 + 0.025 * i
        row = []
        for t2 in t2s:
            row.append(best_u(t1, t2, step=0.1)[0])
        pr("  %.3f   " % t1 + "".join("%+9.4f" % v for v in row))
    pr("")
    pr("  给定 theta2 时所需最小 theta1 / 给定 theta1 时所需最小 theta2:")
    for t2 in (0.35, 0.40, 0.45, 0.50, 0.75, 1.00):
        pr("    theta2 = %.2f  ->  theta1_min = %.4f" % (t2, theta_min_opt(lo=0.30, hi=0.95, theta2_fixed=t2)))
    for t1 in (0.40, 0.45, 0.50, 0.75, 1.00):
        pr("    theta1 = %.2f  ->  theta2_min = %.4f" % (t1, theta_min_opt(lo=0.15, hi=0.95, theta1_fixed=t1)))
    pr("")
    pr("=" * 78)
    pr("D. 文献中 theta=1/2 处的陈氏常数 (陈氏单位) 及按 dM/dtheta 线性外推的 theta_min (粗略, 启发式)")
    base = 2 * best_u(0.5, 0.5)[0]
    dMd = (best_u(0.5, 0.5, step=0.1)[0] - best_u(topt, topt, step=0.1)[0]) / (0.5 - topt)
    pr("   本文简单泛函 (u 最优): 常数 %.4f ; 平均斜率 dM/dtheta = %.3f (我方单位)" % (base, dMd))
    for name, const in (("Chen 1973", 0.67), ("Halberstam-Richert 1974", 0.689), ("Chen 1978", 0.7544),
                        ("Chen 1978b", 0.81), ("Cai-Lu 2002", 0.8285), ("Wu 2004", 0.836),
                        ("Cai 2008", 0.867), ("Wu 2008", 0.899)):
        dM = (const - base) / 2.0
        pr("   %-26s 常数 %.4f  ->  外推 theta_min ~ %.3f" % (name, const, topt - dM / dMd))
    pr("")
    pr("E. theta 增大时 (EH 型) 的余量: theta1=theta2=theta")
    for th in (0.5, 0.55, 0.6, 0.7, 0.8, 0.9, 1.0):
        mb, ub = best_u(th, th, step=0.1)
        pr("   theta=%.2f  M*=%.4f  (陈氏单位 %.4f) u*=%.1f" % (th, mb, 2 * mb, ub))


if __name__ == "__main__":
    main()
