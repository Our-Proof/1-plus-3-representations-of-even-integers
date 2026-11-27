# Lee 单特征估计、表格量词及半开区间

本项从 2026-11-26 11:04:22 UTC 开始。与 r06 交换，并交负责人。采用 Lee 的 2023 年 3 月 9 日 v2。单特征公式依赖相应 Dirichlet GRH；其推导另用到普通 RH 的短区间素数定理。两项均须由项目上游取得。下文另给绕开该短区间定理的初等计数替代。

## 固定表行的适用范围

Lee 定理 4.2 和 4.3 要求 $x\ge x_0\ge\max(e^{10},q)$。推论 4.4 的显示题面写作 $x\ge\max(e^{10},q)$，但右边还有 $\Omega_i(x_0)$，其证明明示由定理 4.3 加 (33) 得到，故未经另证沿用表 5 某一行时仍需 $q\le x_0\le x$。表 5 末行为 $x_0=e^{500}$。一般的原始特征可用同文 (26)，其题面仅要求 $x\ge x_0\ge e^{10}$，允许模数越过 $x_0$，此时保留显式 $g_2(q)$。[Lee §§4.1–4.2，(26)、推论 4.4](https://arxiv.org/html/2301.13457v2#S4)

还有一个影响表 5 的推导步骤。(20) 将 $|\psi(x,\chi)-[\psi_1(x+h,\chi)-\psi_1(x,\chi)]/h|$ 上估为 $\psi(x+h)-\psi(x)$；定理 3.2 控制 $|\psi(x+h)-\psi(x)-h|$。取 $h=\sqrt x\log x$，二者直接给 $(1+k_3)h-k_4$。印出的 (21) 写作 $k_3h-k_4$，这个直接推导少付了 $h$。下式保留整个 $h$。[定理 3.2、表 4、(20)–(21)](https://arxiv.org/html/2301.13457v2#S3)

## 适用于不定导子的一致估计

设 $x\ge e^{10}$，$3\le q\le x$，$\chi\bmod q$ 本原且非主，$t=\log x$。固定 $x_0=e^{10}$。定理 2.4 表 3 首行给 $k_1=3.10557,\ k_2=2.36179$；表 4 首行给 $k_3=1.86054,\ k_4>0$。由 (26)、上述改正及 (33) 得
$$
|\theta(x,\chi)|\le\sqrt x\log x\left(\frac{\log x}{8\pi}+\frac{\log q}{2\pi}+10.2\right).
$$
具体地，(26) 的 $g_1=k_1+e^{-t/2}+e^{-t}$；$k_2\log q/t\le k_2$。两支 $g_2(q)$ 同时由 $318+.593\log\log q\,(\log q)^2+.0758\sqrt q\log q+2.751\log q$ 控制，所以
$$
g_2(q)/(\sqrt x\log x)\le318e^{-t/2}/t+.593t\log t\,e^{-t/2}+.0758+2.751e^{-t/2}<.401.
$$
右侧各个非恒定项从 $t=10$ 起递减。最后加 $1+k_3+1.44270$，常数和 $<10.179$。这里引入 $q\le x$ 只为约束 $g_2(q)$。表 3 的独立的零点和估计及式 (26) 对本原非主特征都允许固定 $x_0=e^{10}$。[Lee 定理 2.4、表 3](https://arxiv.org/html/2301.13457v2#S2)；[Lee (26)、(33)](https://arxiv.org/html/2301.13457v2#S4)

也能以 $10.3$ 取代 $10.2$，完全跳过 (21)、定理 3.2、表 4 及 (33)。取 $h=\sqrt x\log x$。Montgomery–Vaughan (1.12) 给 $(x,x+h]$ 内素数的总 $\log p$ 权至多 $2h\log(x+h)/\log h<4.03h$，因 $h/x\le10e^{-5}$，$\log h\ge(\log x)/2$。Rosser–Schoenfeld (3.39) 把该区间内高次素数幂总权上估为 $1.02\sqrt{x+h}+3(x+h)^{1/3}<.165h$，并给 $|\psi(x,\chi)-\theta(x,\chi)|<.160h$。用 (20)、(26) 合并，常数和仍小于 $10.3$。此替代仅调用 (26) 的 Dirichlet 零点输入及两项经典无条件结果。[Montgomery–Vaughan 定理 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)；[Rosser–Schoenfeld 定理 14、(3.39)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=8)

## 半开窗口及换回全导子小段

取 $e^{10}\le Z<Y\le2Z$，$3\le q\le Z$。设 $B=\sqrt Y[\log Y/(8\pi)+\log q/(2\pi)+10.3]$。对 $(Z,Y]$ 应用 Abel，一个端点各付 $B$，积分项由 $B\int_Z^Y dt/(t\log t)$ 控制。由 $(Z,Y]$ 改成 $[Z,Y)$ 最多涉及两个素数，故
$$
\left|\sum_{Z\le p<Y}\chi(p)\right|
\le B\left(2+\log\frac{\log Y}{\log Z}\right)+2.
$$
再去 $p\mid m$ 最多付 $\omega(m)$。若用诱导到模 $qm$ 的非本原特征，同一删素费用已经处理了它与本原特征之差。主特征须在前一正交步骤中单独居中。

标准转换取 $z=N^{1/8}\le Z<Y\le N^{1/3}$。在 $L=\log N\ge2000$、$3\le q\le R_0=Y^{1/4}$ 时，$q\le Z$ 且 $\log Y\ge250$，故上式给
$$
\left|\sum_{Z\le p<Y,\ p\nmid m}\chi(p)\right|<.242\sqrt Y\log Y+2+\omega(m).
$$
此处采用较宽的 $10.3$ 常数；直接计算 $(2+\log(1+\log2/250))(1/(4\pi)+10.3/250)<.242$。界对两个整数或非整数端点均成立。固定 $m$，每个 $q$ 的本原特征数至多 $\varphi(q)$，被外权 $1/\varphi(q)$ 抵消，故低导子矩形总费用至多
$$
1.1 X\log H\ R_0\left(.242\sqrt Y\log Y+2+\log H/\log 2\right).
$$
用 $.242\cdot 1.1/6<.04437$、$\log H\le L/2$，其上界为 $.045 WL^2e^{-L/32}$，$W=XY$。配第五轮 Abel 导子和，大导子中的 $W/R_0$ 一项至多 $.55 WL e^{-L/32}$；中项另有 $e^{-L/16}$。故该切点能使转换的指数衰减部分取 $e^{-L/32}$。本项确认这一余项的改善；更短筛区的正性预算仍须另算。若参数改变了 $z=N^{1/8}$，应按实际 $\log Z$ 重算常数。[第五轮 Abel 导子求和](r04.md)
