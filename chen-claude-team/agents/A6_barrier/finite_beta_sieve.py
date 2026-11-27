#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
finite_beta_sieve.py -- "显式线性筛自身的低阶损失": 有限 z 处 beta-筛 (beta=2) 主项的精确值
                        与渐近值 V(z)F(s), V(z)f(s) 的偏差.

g(p) = 1/(p-1) (p 奇素数; 对应 N = 2^k 这一最坏情形, 即所有奇素数都参与筛).
Rosser-Iwaniec beta=2 筛的权 lambda^+_d = mu(d) 当且仅当对所有奇数 m: p1...p_{m-1} p_m^3 < D;
                      lambda^-_d 对所有偶数 m 同理 (d = p1>p2>...).
主项 V^+-(D,z) = sum_{d | P(z)} lambda^+-_d g(d) 满足精确递推 (按 z 递增加入素数 p):
     V^-(D, p+) = V^-(D,p) - g(p) V^+(D/p, p)
     V^+(D, p+) = V^+(D,p) - [p^3 < D] g(p) V^-(D/p, p)
在 log D 的均匀网格 (步长 h) 上做动态规划; V 关于 D 是右连续阶梯函数, 网格化:
对 V^+ (上界筛) 取 D 向下取整到网格 (可行域变小 -> 这是一个合法的、水平 <= D 的筛, 数值略保守),
V^-(D/p) 同样向下取整. 因而结果是"某个合法筛"的精确主项, 偏差在 O(h) 量级的水平损失之内.

输出: 对若干 z, s:  V^+/V(z) 对 F(s),  V^-/V(z) 对 f(s), 以及相对差.
用法: python finite_beta_sieve.py > out_finite_sieve.txt
"""
import math
import sys
from sievefun import LinearSieve

S = LinearSieve(n=2000, smax=14)


def primes_upto(n):
    sv = bytearray([1]) * (n + 1)
    sv[0:2] = b'\x00\x00'
    for i in range(2, int(n ** 0.5) + 1):
        if sv[i]:
            sv[i * i::i] = bytearray(len(sv[i * i::i]))
    return [i for i in range(n + 1) if sv[i]]


def run(logz_list, smax=6.0, h=0.004):
    zmax = math.exp(max(logz_list))
    ps = [p for p in primes_upto(int(zmax) + 1) if p > 2]
    nD = int(smax * max(logz_list) / h) + 2
    Vp = [1.0] * nD       # V^+(D, current z), index i <-> log D = i*h
    Vm = [1.0] * nD
    out = {}
    targets = sorted(logz_list)
    ti = 0
    Vz = 1.0
    for p in ps + [None]:
        # record when current sifting range reaches target z (primes < z included so far)
        while ti < len(targets) and (p is None or p >= math.exp(targets[ti])):
            lz = targets[ti]
            rec = []
            for s in (1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 5.0, 6.0):
                i = int(s * lz / h + 1e-9)
                if i < nD:
                    rec.append((s, Vp[i] / Vz, Vm[i] / Vz))
            out[lz] = (Vz, rec, p)
            ti += 1
        if p is None or ti >= len(targets):
            break
        lp = math.log(p)
        g = 1.0 / (p - 1.0)
        sh = int(math.ceil(lp / h - 1e-12))        # D/p rounded down on the grid
        i3 = int(math.floor(3.0 * lp / h)) + 1      # first index with log D > 3 log p
        # update in place needs old values of the other array at smaller indices -> compute new arrays
        newm = Vm[:sh] + [a - g * b for a, b in zip(Vm[sh:], Vp)]
        st = max(i3, sh)
        newp = Vp[:st] + [a - g * b for a, b in zip(Vp[st:], Vm[st - sh:])]
        Vm, Vp = newm, newp
        Vz *= (1.0 - g)
    return out


def main():
    logzs = [3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0]
    res = run(logzs)
    print("有限 beta-筛主项与渐近值之比  (g(p)=1/(p-1), p>=3;  log D 网格步长 0.004)")
    print("列: s | V+/V(z) | F(s) | 比值-1 || V-/V(z) | f(s) | 差 (V-/V - f)")
    for lz in logzs:
        Vz, rec, p = res[lz]
        print("")
        print("log z = %.1f (z=%.0f):  V(z) = %.6f ;  V(z) log z / (2 C2 e^-g) = %.5f"
              % (lz, math.exp(lz), Vz, Vz * lz / (1.3203236316937391 * 0.5614594835668851)))
        for (s, vp, vm) in rec:
            F, f = S.F(s), S.f(s)
            print("   s=%.1f  V+/V=%8.5f  F=%8.5f  rel=%+.4f  ||  V-/V=%8.5f  f=%8.5f  diff=%+.4f"
                  % (s, vp, F, vp / F - 1.0, vm, f, vm - f))


if __name__ == "__main__":
    main()
