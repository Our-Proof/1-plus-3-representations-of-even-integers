#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
run_asymptotic.py -- 推广族 (u, bs, lam) 上的渐近主项余量与 theta_min.
用法:  python run_asymptotic.py > out_asymptotic.txt
"""
import math
import sys
import time
from chenlib import Family, M_exact, S, EMG, Csw, mu0, mu1, mu2

t0 = time.time()
pr = print
F2 = Family(R=2)
pr("# 网格: u in [%.1f, %.1f] 步长 0.5;  bs 步长 %.3f (含 1/3);  lam in {1/3, 1/2, 1};  组合数 %d  (预计算 %.1fs)"
   % (F2.us[0], F2.us[-1], F2.dbs, len(F2.grid) * 3, time.time() - t0))

chen_only = lambda u, bs, lam: abs(bs - 1.0 / 3.0) < 1e-9 and abs(lam - 0.5) < 1e-9

pr("")
pr("=" * 90)
pr("A. P_2: 余量 M*(theta) = max_{u,bs,lam} M(theta,theta)  (单位 SG*N/log^2 N)")
pr("   '陈原族' = 限制 bs=1/3, lam=1/2 (只对 u 优化);  '推广族' = (u,bs,lam) 全优化")
pr("  theta   陈原族M   (u)    推广族M   (u, bs, lam, mu_tot)       推广族相对余量 M/(e^-g u f)")
rows = []
for i in range(0, 37):
    th = 0.32 + 0.005 * i
    mc, pc = F2.best(th, th, restrict=chen_only)
    mg, pg = F2.best(th, th)
    u, bs, lam, mt = pg
    rel = mg / (EMG * u * S.f(th * u)) if S.f(th * u) > 0 else float('nan')
    pr("  %.3f  %+9.4f  (%4.1f)  %+9.4f  (%4.1f, %.3f, %.3f, %.4f)   %+7.4f"
       % (th, mc, pc[0] if pc else 0, mg, u, bs, lam, mt, rel))
    rows.append((th, mc, mg))
pr("")
tc = F2.theta_min(lo=0.30, hi=0.60, restrict=chen_only)
tg = F2.theta_min(lo=0.25, hi=0.60)
pr("  theta_min (theta1=theta2):   陈原族 %.4f ;   推广族 %.4f" % (tc, tg))
for th in (tg, 0.45, 0.5):
    mg, pg = F2.best(th, th)
    u, bs, lam, mt = pg
    me, sp, mte = M_exact(th, th, u, bs, lam)
    pr("  复核 (GL 高精度) theta=%.4f at (u=%.1f, bs=%.3f, lam=%.3f): 网格 M=%.5f, 精确 M=%.5f (筛部分 %.5f, mu_tot %.5f)"
       % (th, u, bs, lam, mg, me, sp, mte))

pr("")
pr("=" * 90)
pr("B. P_2 二维表: max M(theta1, theta2) (推广族).  行 theta1 (普通筛), 列 theta2 (转换筛)")
t2s = [0.20, 0.25, 0.30, 0.35, 0.40, 0.45, 0.50, 0.60, 0.80, 1.00]
pr("  th1\\th2 " + "".join("%8.2f" % t for t in t2s))
for i in range(0, 17):
    t1 = 0.30 + 0.025 * i
    pr("  %.3f   " % t1 + "".join("%+8.3f" % F2.best(t1, t2)[0] for t2 in t2s))
pr("")
pr("  给定 theta2 的最小 theta1 (推广族 | 陈原族):")
for t2 in (0.25, 0.30, 0.35, 0.40, 0.45, 0.50, 0.75, 1.00):
    pr("    theta2=%.2f : theta1_min = %.4f | %.4f" % (
        t2, F2.theta_min(lo=0.25, hi=0.99, theta2_fixed=t2), F2.theta_min(lo=0.25, hi=0.99, theta2_fixed=t2, restrict=chen_only)))
pr("  给定 theta1 的最小 theta2 (推广族 | 陈原族):")
for t1 in (0.35, 0.40, 0.45, 0.50, 0.55, 0.60, 0.75, 1.00):
    pr("    theta1=%.2f : theta2_min = %.4f | %.4f" % (
        t1, F2.theta_min(lo=0.05, hi=0.99, theta1_fixed=t1), F2.theta_min(lo=0.05, hi=0.99, theta1_fixed=t1, restrict=chen_only)))

pr("")
pr("=" * 90)
pr("C. 各 lam 单独的 theta_min (推广族, theta1=theta2)")
for lam0 in F2.lams:
    r = lambda u, bs, lam, l0=lam0: abs(lam - l0) < 1e-9
    pr("    lam = %.3f : theta_min = %.4f" % (lam0, F2.theta_min(lo=0.25, hi=0.7, restrict=r)))

pr("")
pr("=" * 90)
pr("D. 校准: 同一族对 P_3 (R=3, 带转换) 的 theta_min; 文献 (Matomaki-Zuniga Alterman 2025) 优化后的值为 0.267")
F3 = Family(R=3)
t3 = F3.theta_min(lo=0.15, hi=0.6)
pr("    P_3 推广族 theta_min (theta1=theta2) = %.4f" % t3)
mg, pg = F3.best(t3 + 0.01, t3 + 0.01)
pr("    最优参数 (theta=%.3f): u=%.1f bs=%.3f lam=%.3f mu_tot=%.4f, M=%.4f" % (t3 + 0.01, pg[0], pg[1], pg[2], pg[3], mg))
for th in (0.25, 0.30, 0.35, 0.40, 0.45, 0.50):
    mg, pg = F3.best(th, th)
    pr("    theta=%.2f  M_3*=%+.4f  (u=%.1f, bs=%.3f, lam=%.3f)" % (th, mg, pg[0], pg[1], pg[2]))
pr("")
pr("# 总用时 %.1fs" % (time.time() - t0))
