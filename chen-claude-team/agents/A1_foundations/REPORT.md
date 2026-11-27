# A1_foundations 报告：外部依赖台账（G2 的地基）

> 存档说明：A1 席的写文件工具拒绝了子席写入本报告，报告全文由 A1 在最终回复中交回，负责人按用户"保存结果"的要求代为落盘。正文为 A1 原文。

席位：A1_foundations　|　核查日：2026-11-26　|　方法：逐条访问一手来源（arXiv TeX 源、出版社页面、作者主页、核验页面、GitHub API/README），本地存档在 `sources/`。
凡是没读到原文、只读到摘要/元数据/二手转述的地方，表中一律明说。信任层级定义见 §2 表头。

## 1. 结论清单

| # | 结论 | 标签 | 证据 |
|---|---|---|---|
| C1 | 二元哥德巴赫对所有偶数 4 ≤ n ≤ 4·10¹⁸ 已验算，端点 4·10¹⁸ 含在内（作者摘要原文 "all even numbers not larger than 4·10¹⁸"）。此后未见可信的更高已发表纪录；Gridbach 声称 4·10¹⁸+7·10¹³ 仅为博客自述，不可用。 | 【有限计算】（外部已发表） | Oliveira e Silva–Herzog–Pardi, Math. Comp. 83 (2014) 2033–2060；https://sweet.ua.pt/tos/bib/4.12.html ；`sources/tos_bib412.txt` |
| C2 | 无条件：每个偶数 N > exp(exp(32.7)) 是素数加"平方自由、>1、至多两个素因子"的数（BJS Corollary 4，η>1 在 §10 证明里显式扣除）。全范围推论只有"至多 e^{29.3} 个素数之积"（BJS Theorem 5），且该推论不排除 1。 | 【已证·待复核】（期刊已发表；本席只核了陈述与 §10，未复算筛） | arXiv:2207.09452v6 TeX；IJNT 21 (2025) 2497–2572；`sources/src_2207.09452v6/` |
| C3 | BS 的 GRH 版：期刊版摘要确为 exp(exp(14))；arXiv 只有 v1，仍为 15.85。期刊全文在付费墙后，本席未读到期刊版定理正文。所用假设（按 v1）只是 Dirichlet L 函数的 GRH（经 Ernvall-Hytönen–Palojärvi Thm 1）加普通 RH（Schoenfeld）。结论同样是"平方自由 η>1、至多两个素因子"。原文无全范围推论。 | 【依赖 Dirichlet-GRH】 | https://link.springer.com/article/10.1007/s11139-024-00866-x ；`sources/springer_BS.txt`；`sources/src_2211.08844v1/main.tex` |
| C4 | BS arXiv v1 的双线性引理（v1 编号 Lemma 9，源标签 lem:bil；式 (16)–(17)）有一处漏项：大筛步骤把 12·D_k·√(XY) 印成 12·D*（TeX 第 615–617 行），并原样进入引理陈述中 m(X,Y,D*) 的末项（19.044·D*…）。BJS v6 的对应步骤（TeX 第 1590–1598 行）是正确的 12·D_k·√(XY)。按 v1 印刷参数（A=4, ε₁=10⁻²⁰）补回后，余项约为主项的 10¹⁶ 倍；改取 A≈7 看来可修复。期刊版是否已更正未能核实。 | 【障碍/否定结果】（v1 印刷证明该步不成立）＋【启发式】（量级与可修复性估计） | 同上；`numbers.py` |
| C5 | Alpöge 工程的形式化主定理：对每个模 N≥1、每个 Dirichlet 特征 χ（本原与否均可，含主特征），Re s>1/2 时 L(χ,s)≠0（仅排除 χ=1 且 s=1）；开带 0<Re s<1 内零点实部为 1/2。只用 `propext, Classical.choice, Quot.sound`。多个独立内核接受。未见已报告的错误、撤回或内核拒绝；也没有同行评议论文，没有完整的人类可读证明。 | 【依赖 Dirichlet-GRH】的来源本身 | https://math.mit.edu/~drew/grh/ ；https://mrubinst.github.io/grh-lean-verification/ ；`sources/sutherland_grh.txt`、`sources/rubinstein_grh.txt` |
| C6 | Lean FRO/Mathlib 11-21 联合声明的正文只认证了 Mathlib 的 `RiemannHypothesis`，全文未出现 Dirichlet 或 L-function。Dirichlet-GRH 三条定理的核验来自 Sutherland（comparator 对五条定理）与 Rubinstein。简报第 3 节的说法偏宽。 | 【已证·待复核】（文献事实，本席读了声明全文） | https://leanprover-community.github.io/blog/posts/riemann-hypothesis/ ；`sources/lean_blog_rh.txt` |
| C7 | 全范围 1+k 的已发表基线：Johnston–Starichkova（Acta Math. Hungar. 177 (2025) 163–192；arXiv:2208.01229v3）。无条件 K=395（v3 Theorem 1.3），GRH 下 K=31（Theorem 1.4），对所有偶数 N≥4；定理编号按 TeX 计数推得。分段：N ≥ exp(exp(5.077))≈e^{160.3} 时 Ω≤17；e^{104}≤N<e^{160.3} 时 K=31；N<e^{104} 时 K=25。所用 GRH 仅经 Grenié–Molteni（分圆域）与 Schoenfeld，Dirichlet-GRH 足够。各段的 m 都可取 ≥2（§3.7）。 | 【依赖 Dirichlet-GRH】K=31；【已证·待复核】K=395 | `sources/src_2208.01229v3/main.tex` 第 112–118、386–397、770–787、898–911 行 |
| C8 | 11-20 之后确有人用新 GRH 声称更低的显式陈氏阈值：GitHub `Patric-Lee/explicit-chens-theorem`（11-22/23 连续提交）声称以全 Dirichlet-GRH 为唯一附加公理，Lean 证明每个偶数 N ≥ 3^145000（log N ≈ 159,298.8，loglog ≈ 11.9785）为 1+2。自述未做独立 comparator/异内核核验。未见任何严肃的全范围 1+2 声称。 | 【未完成】（外部自述，本席未编译、未审读） | https://github.com/Patric-Lee/explicit-chens-theorem ；`sources/readme_Patric-Lee_explicit-chens-theorem.md`、`sources/patriclee_SUB12.md` |
| C9 | VPS99 提到的四份候选稿都存在，全部未评议：Hubbard v4（Hexagon，AI 生成，T(13.375)，以 BS 期刊版 Thm 4–7 为未验证假设）；Wang（Zenodo v4，T(29.28)，无条件）；Huang（GitHub，AI 生成，exp(24274)）；Anderson（Preprints.org 202605.0735，exp(50)，访问 403，未读到原文）。 | 【未完成】（均不可作依赖） | §3.6 |
| C10 | GRH 下可直接做显式筛的工具已逐条取到原文陈述（§3.5）。GRH 下哥德巴赫例外集未找到显式版本。 | 【依赖 Dirichlet-GRH】 | §3.5 |
| C11 | BJS/BS 显式线性筛的 ε 条件只对顶层 z>exp(4000)（BS：z>exp(1000)）证明；Jurkat–Richert 归纳是否需要所有较低层 w<z 用同一 ε，原文未交代。Hubbard v4 Remark 1 与 VPS99 第 1–2 轮都独立提出同一疑点。本席未解决。 | 【未完成】（待 A2/A3 审） | BJS v6 TeX 第 1132–1136 行；BS v1 TeX 第 494–503 行；`sources/hexagon_2610.00560v4.txt` |

## 2. 台账表

信任层级：**T1** 同行评议已发表，且本席读到了定理原文（arXiv 同文 TeX）；**T2** 同行评议已发表，本席只读到摘要/元数据；**T3** 知名作者 arXiv 预印本；**T4** 形式化证明加多方独立内核核验，无评议论文；**T5** 未评议稿/AI 生成稿/仓库自述；**T6** 博客或无法访问。

| 条目 | 确切陈述（本席读到的） | 编号/版本 | URL（已实际访问） | 原文关键句 | 层级 | 与 VPS99 是否一致 |
|---|---|---|---|---|---|---|
| 1 哥德巴赫验算 | 所有偶数 4 ≤ n ≤ 4·10¹⁸，含右端点 | Math. Comp. 83 (2014), no. 288, 2033–2060；电子版 2013-11-18 | https://sweet.ua.pt/tos/bib/4.12.html （200）；AMS 页面 403 未读 | "confirmed to be true for all even numbers not larger than 4· 10^18" | T2 | 一致。VPS99 说"§1.3 最后一个工作单元包含右端"，AMS PDF 403，该细节未能核实，但摘要措辞支持含端点 |
| 1b 更高纪录 | Gridbach（H. J. Nakata）自称验到 4·10¹⁸+7·10¹³；GoldbachGPU 只到 10¹²（arXiv:2603.02621）；另一篇到 10¹³（arXiv:2603.07850，仅见检索摘要） | 博客 | https://medium.com/@jay_gridbach/grid-computing-shatters-world-record-for-goldbach-conjecture-verification-1ef3dc58a38d ；https://arxiv.org/abs/2603.02621 | "I'm not sure how to get this recognized as an official record" | T6 | VPS99 未用 |
| 2 BJS 主定理 | 偶数 N > exp(exp(32.7))：π₂(N) > 2·10⁻⁴·U_N·N/log²N | Theorem 3，arXiv v6（2025-06-25）；IJNT 21(10) 2497–2572，DOI 10.1142/S1793042125501192（元数据经 doi.org，出版社正文未读） | https://arxiv.org/abs/2207.09452 ；https://arxiv.org/html/2207.09452v6 | "If N> exp(exp(32.7)), then π₂(N) > 2·10⁻⁴·U_N N/log²N" | T1 | 一致 |
| 2b BJS 推论 | 每个偶数 N > exp(exp(32.7)) = 素数 + 平方自由、至多两个素因子的数。推论陈述本身没写 η>1；§10 定义 π₂*(N) 时写明 η>1，并用 π₂* ≥ π₂ − 1 − √N | Corollary 4；证明在 §10 | 同上 | "either η = 1, or η has two identical prime factors … π₂*(N) ≥ π₂(N) − 1 − √N > … > 0" | T1 | 一致。注意是严格 N > 阈值 |
| 2c BJS 全范围 | 所有偶数 N ≥ 4 = 素数 + 至多 e^{29.3} 个素数之积；证明用 Dudek"每个 >2 的整数 = 素数 + 平方自由数"，平方自由数可以是 1 | Theorem 5 | 同上 | "computing the largest k such that ∏_{i≤k} p_i ≤ e^{e^{32.7}} … e^{29.2}<k<e^{29.3}" | T1 | VPS99 未引用 |
| 2d BJS 方法极限 | 作者自述：此法无条件做不到 exp(exp(22)) 以下（除非排除 Siegel 零点），连 exp(exp(30)) 都难 | §9 | 同上 | "it would be impossible to prove Theorem 3 for N ≥ exp(exp(22))" | T1 | — |
| 3 BS（期刊） | GRH 下每个偶数 > exp(exp(14)) = 素数 + 至多两个素因子的数 | Ramanujan J. 64 (2024) 1213–1242；收稿 2022-12-27，接受 2024-02-25，上线 2024-05-03 | https://link.springer.com/article/10.1007/s11139-024-00866-x （摘要可读，正文付费墙） | "every even integer larger than exp(exp(14)) can be written as the sum of a prime number and a number that has at most two prime factors"；脚注 "We can assume N > exp(exp(10)) since the final bound for N is higher" | T2 | 阈值 14 一致并已查实。定理编号、常数、推论形式本席未读到 |
| 3b BS（预印本） | GRH 下 N > exp(exp(15.85))：π₂(N) > 4·10⁻⁴·U_N N/log²N；推论：素数 + 平方自由 η>1、至多两个素因子 | Theorem 3、Corollary 1；arXiv 仅 v1（2022-11-16） | https://arxiv.org/abs/2211.08844 ；TeX 源 | "π′₂(N) ≥ π₂(N) − √N − 1, where 1 counts the representation N = p + 1" | T3 | 一致 |
| 3c BS 的假设 | Lemma 1：RH ⇒ \|π(x)−li(x)\| ≤ √x log x/(8π)；Lemma 3：GRH ⇒ \|π(N;d,a) − li(N)/φ(d)\| ≤ q_G(X₂)√N log N，3≤d≤√X₂，q_G ≤ 0.640（X₂ ≥ 4·10¹⁸），来自 EHP Thm 1；大模用无条件大筛。没有别的假设 | v1 §2、§4 | 同上 | "Apply q ≤ √N to [EHP, Theorem 1]" | T3 | 一致 |
| 3d BS v1 漏项 | 见 C4 | v1 Lemma 9 证明，式 (16) | 同上 | "≤ (144(D*)²+12(X+Y)+XY/D₀²)^{1/2}(XY)^{1/2} ≤ (12D* + 2√3(√X+√Y)√(XY) + XY/D₀)" | — | 与 VPS99 的发现一致（"BS v1 式 (16) 的根式带有 12R√(XY)，印刷上界写为 12R"），本席独立逐行确认 |
| 4 Alpöge 主定理 | 五条：`riemannHypothesis`；`riemannZeta_eq_zero_re`；`LFunction_ne_zero_of_half_lt_re : ∀ N [NeZero N] (χ : DirichletCharacter ℂ N) s, 1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → LFunction χ s ≠ 0`；`LFunction_eq_zero_re : … 0 < s.re → s.re < 1 → LFunction χ s = 0 → s.re = 1/2`；本原版 | 原版 lean.tar.gz sha256 9631b4f0…c7fc（Lean 4.33.1/Mathlib 0df444a3）；精简版 lsernau/grh-lean 72fead10（Lean 4.35.0） | https://math.mit.edu/~drew/grh/ ；https://mrubinst.github.io/grh-lean-verification/ ；https://math.mit.edu/~drew/shortgrh/ | "For every modulus N ≥ 1 and every Dirichlet character χ modulo N, primitive or not, L(χ, s) ≠ 0 whenever Re s > 1/2. The one excluded case is the trivial character at s = 1" | T4 | 一致 |
| 4b 核验范围 | Sutherland：17.5 万模块全编译、五定理仅三条标准公理、leanchecker 全模块重放、nanoda/con-leche/con-ron/lean4lean/Lean 默认与 paranoid 内核全接受、沙箱重建导出逐字节一致、`lake comparator` 通过（11-25 21:49 UTC）。Rubinstein：独立下载比对哈希、手读陈述、静态扫描、全编译、公理检查、内核重放、nanoda 检 1,484,729 条声明 | 页面更新至 11-25 / 11-21 | 同上 | "Scope. 'GRH' here means Dirichlet L-functions: all moduli and all characters. Dedekind zeta functions, Hecke L-functions and automorphic L-functions in general are not among the statements that were checked." | T4 | 一致。条目 4 确为 `LFunction_eq_zero_re`；Rubinstein 确覆盖五条 |
| 4c 联合声明 | 只认证 RH | 2026-11-21 13:55 | https://leanprover-community.github.io/blog/posts/riemann-hypothesis/ | "We hereby certify that both the statement and the proof of the Riemann Hypothesis are correct." | T4 | 简报第 3 节表述偏宽 |
| 4d 已知问题 | 未见错误报告或撤回。保留意见：无人类可读完整证明；Rubinstein 的解读稿只讲 ζ 且主不等式 (M) 未在其中证明；Granville、Radziwiłł 批评不可理解性（经 Wikipedia）；Tao 博文未下正确性判断 | — | https://en.wikipedia.org/wiki/Alp%C3%B6ge's_proof_of_the_Riemann_hypothesis ；https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/ ；https://akmaier.substack.com/p/a-claimed-proof-of-the-riemann-hypothesis | Sutherland："It relies on those kernels and on Mathlib's definitions being what they are intended to be." | 二手 | — |

条目 5、6、7 见 §3.5、§3.6、§3.7。

## 3. 分项细节

### 3.1 哥德巴赫有限验算

- 范围：偶数 n，4 ≤ n ≤ 4·10¹⁸，右端闭。摘要第二句："Using a result of Ramaré and Saouter, it follows that the odd Goldbach conjecture is true up to 8.37·10²⁶."
- 同一文献的 Table 8 给出素数间隙数据，BS v1 Lemma 6 用它得到"x ≥ 9551 时 [0.996x, x] 内有素数"（x ≤ 4·10¹⁸ 段）。
- 更高纪录：没找到 2014 年之后被期刊接受的更高验算。Gridbach 没有论文、没有独立复核，不要并入覆盖表。本席只做了有限次检索，不能排除遗漏。

### 3.2 BJS（无条件）

- 版本史：v1 2022-07-15 → v6 2025-06-25。早期版本阈值是 34.5（BS v1 引用的 "Corollary 4" 就是 34.5），v6 为 32.7。
- π₂(N) 计"素数 + semi-prime"，文中 semi-prime 指"至多两个素数之积"；§10 明确把 η=1 当作需要扣除的情形。所以 Theorem 3 的计数可能含 N=p+1，要满足命题 S 必须用 Corollary 4 及其证明。
- 线性筛 Theorem 6 要求 0 < ε ≤ 1/74（v6；旧版与 BS v1 写 1/63）。Table 1：ε⁻¹=74 时 C₁=631、C₂=630；ε⁻¹=76 时 559/559；ε⁻¹=100 时 276/277。
- ε 的显式引理（v6 TeX 1132–1136 行）：z > exp(4000)、u₀=10⁹，对所有 u₀<u<z 有 ∏_{u≤p<z}(1−1/(p−1))⁻¹ < (1+1.452·10⁻⁷)·log z/log u。只覆盖顶层 z（见 C11）。

### 3.3 BS（GRH）

- "14 还是 15.85"已查实：期刊版 14，预印本 15.85。Springer 页面的 `dc.description` meta 与摘要正文都写 exp(exp(14))。arXiv 从未更新，Wikipedia 也仍写 15.85，所以此前搜不到。
- 期刊版正文未读。二手信息（Hubbard 稿的摘要与 README，T5，仅供定位）：期刊版有 Theorems 4（线性筛）、5、6、7，Corollary 1 在 §5.5 第 1241 页；Hubbard 称期刊版自身参数下主项常数 > 0.0045，并称期刊把 U_N 印成没有因子 2。这些都不是本席读到的原文。
- v1 的编号：Lemma 8 是 ε(u) 引理（z>exp(1000)，9551≤u<z），Lemma 9 是双线性引理，Theorems 5/6/7 是三处筛的界。
- v1 的参数（§5.4）：X₂=exp(exp(15.85))，u=10^{4.27}，α₁=α₂=α₃=10^{−2.61}，A=4，ε₁=10⁻²⁰，ε=1/8137，C₁=112，C₂=114；SageMath 9.3。
- 双指数阈值的结构性来源（本席从 v1 Theorem 5 的条件读出，属解读）：筛水平要吸收 Q=∏_{p<u}p ≈ e^u，条件是 N^α/log^{A+1}N ≥ e^u，即 log N ≳ u/α；而 ε(u)≈2/u 必须小到 ε·C(ε) 不吃掉陈氏主项的薄余量，迫使 u≈10⁴、α≈2.5·10⁻³。v1 在阈值处该条件的余量只有约 74（`numbers.py`）。对照：JS 做 1+17 时取 u₀=30、α=0.285 就够，阈值掉到 e^{160}。
- 漏项细节：大筛给出 (1/D_k)·((X+12D_k²)(Y+12D_k²)·XY)^{1/2}，展开后首项应为 12·D_k·√(XY)。v1 写成 12D*，于是式 (17) 与 m(X,Y,D*) 的末项都少了 √(XY)。应用处 XY≈N、D*=√N/log^{A+1}N，补回后每个 j 贡献约 13·N/log^A N，而 j 的个数约 5·log N/(24·log(1+ε₁)) ≈ 2·10¹⁹·log N。这是手算估计，不是证明。

### 3.4 Alpöge 的 RH / Dirichlet-GRH

- 接口事实：
  1. 特征范围：`DirichletCharacter ℂ N`，任意 N≥1，不要求本原，含主特征（N=1 即 ζ）。
  2. 区域：定理 3 是整个半平面 Re s > 1/2 无零点；定理 4 是开带 0<Re s<1。非本原特征在 Re s=0 上的 Euler 因子零点不在陈述范围内，与经典表述相容。
  3. 不含 Dedekind ζ、Hecke、自守 L 函数。分圆域 Q(ζ_q) 的 Dedekind ζ 是 Dirichlet L 之积，所以 Grenié–Molteni 取 L=Q(ζ_q) 的用法落在 Dirichlet-GRH 之内；这一步因式分解是经典事实，但不在五条形式化定理里（Sutherland 页面另有 Robin1984 的 `cyclotomic_corrected_ideal_robin` 作旁证）。
  4. 公理：仅 Lean 三条标准公理。
- 精简版（72fead10）：Sutherland 页面（更新至 11-26 17:27 UTC）记 readable/compact 两版都通过 `lake comparator --paranoid`。
- Schoenfeld 界：Sutherland 页面记有 `AndrewVSutherland/schoenfeld-rh-lean`，Lean 证明"|ψ(x)−x| < √x log²x/(8π)（x≥73.2）⇔ RH"；等价性已过 comparator，界本身的端到端核验在页面更新时仍在运行。
- 状态判断：形式化层面的核验多重且独立；数学内容层面仍无人完整读懂。【依赖 Dirichlet-GRH】标签恰当，不应升格为无条件。

### 3.5 GRH 下的显式工具

| 用途 | 陈述 | 出处（本席读了 arXiv TeX，除非另注） | 备注 |
|---|---|---|---|
| (a) ψ in AP | GRH ⇒ ∀x≥1：\|(\|G\|/\|C\|)ψ_C(x) − x\| ≤ √x[(log x/2π + 2)·log Δ_L + (log²x/8π + 2)·n_L]。取 L=Q(ζ_q)、log Δ_L ≤ φ(q) log q，得 \|ψ(x;q,a) − x/φ(q)\| ≤ √x[(log x/2π + 2) log q + log²x/8π + 2] | Grenié–Molteni, J. Number Theory（DOI 10.1016/j.jnt.2018.12.005），Theorem 1.1；arXiv:1709.07609v3 | v3 说明发表后发现式 (3.4) 印刷错，定理不受影响，若干常数已改。特化到 AP 的写法取自 JS（c_ψ = 5/(8π)+2/log X+2/log²X，q≤x） |
| (a) π in AP | GRH ⇒ ∀x≥2：\|(\|G\|/\|C\|)π_C(x) − ∫₂ˣdu/log u\| ≤ √x[(1/2π + 3/log x) log Δ_L + (log x/8π + 1/4π + 6/log x) n_L] | 同上，Corollary 1.2 | JS 由此得 \|π(x;q,a) − li(x)/φ(q)\| ≤ 0.16·√x log x（3≤q≤√x，x≥4·10¹⁸） |
| (a) π in AP（另一版） | GRH，q≥3，x≥q：\|π(x;q,a) − li(x)/φ(q)\| < (1/(8πφ(q)) + 1/(6π))√x log x + (0.184 log q + 8.396)√x + …（共七项，见 TeX 第 79–85 行） | Ernvall-Hytönen–Palojärvi, Math. Comp. 91 (2022) 1317–1365，Theorem 1；arXiv:2003.01925v4 | ψ 版假设写作 "GRH(q) holds for the number q and all moduli dividing q"。BS 用它得 q_G ≤ 0.640；GM 路线的 0.16 更好 |
| (a) q=1 | RH ⇒ \|π(x) − li(x)\| ≤ √x log x/(8π)，x≥3；\|ψ(x) − x\| < √x log²x/(8π)，x≥73.2 | Schoenfeld, Math. Comp. 30 (1976) 337–360 | 原文未读，经 BS 与 Sutherland 页面转述 |
| (b) 短区间素数 | RH，x≥4：[x, x + (22/25)√x log x] 内有素数 | Carneiro–Milinovich–Soundararajan, Comment. Math. Helv. 94 (2019) 533–568，Theorem 5；arXiv:1708.04122v2 | — |
| (b) 短区间素数 | RH，x≥2，c=1/2+2/log x：(x − c√x log x, x + c√x log x) 内有素数；把 c 换成 c+1 则至少 √x 个 | Dudek–Grenié–Molteni, IJNT（DOI 10.1142/S1793042116500858），Theorem 1.1；arXiv:1503.05403v2 | — |
| (b) AP 短区间素数 | GRH，q≥3，(a,q)=1，h ≥ φ(q)(½log(q²x)+15)√x，x ≥ (8φ(q) log q log log q)²：存在 p≡a (q)，\|p−x\|<h | Dudek–Grenié–Molteni, IJNT 2019（DOI 10.1142/S1793042119500441），第二条主定理（源标签 th:A2）；arXiv:1606.08616v2 | 第一条主定理另有参数表，如 α=1/2, δ=1, ρ=12, m=23：h ≥ φ(q)(½log x + log q + 12)√x，x ≥ (23φ(q) log q)² |
| (c) N(T,χ) | 导子 q>1，T≥5/7，ℓ=log(q(T+2)/2π)>1.567：\|N(T,χ) − (T/π·log(qT/2πe) − χ(−1)/4)\| ≤ 0.22737ℓ + 2log(1+ℓ) − 0.5。无条件 | Bennett–Martin–O'Bryant–Rechnitzer, Math. Comp. 90 (2021) 1455–1482；arXiv:2005.02989（摘要） | 简化版 ≤ 0.247 log(qT/2π) + 6.894 是经 EHP 的引用读到的 |
| (d) 哥德巴赫例外集 | GRH ⇒ E(x) ≪ x^{1/2} log³x（Goldston）。未找到显式常数版本 | 二手：检索工具对 arXiv:1809.06920 的摘述 | 本席未打开原文 |
| (d′) 短区间哥德巴赫数 | RH，∀x≥2：(x, x+123 log²x] 内有偶数是两素数之和 | Chirre–Hagen, arXiv:2512.23534v1；DOI 10.1007/s40993-026-00767-6（Res. Number Theory 12, 2026，元数据） | 前作 Cully-Hugill–Dudek 常数 9696（arXiv:2206.00433） |
| (e) 最小素数 | GRH，q>3：P(a,q) ≤ (φ(q) log q)² | Lamzouri–Li–Soundararajan，arXiv:1309.3595v3，推论（源标签 thmexplicit2）；期刊卷期未核 | v3 更正过旧版 Lemma 6.1 的错，影响的是另两条渐近定理 |

### 3.6 11-20 之后的新进展与候选稿

| 稿件 | 是否存在 | 内容与状态 | 层级 |
|---|---|---|---|
| Patric-Lee/explicit-chens-theorem | 存在。仓库 2026-11-06 建；最近提交 2026-11-23 05:35 UTC "Certify prime moments and prove complete GRH Chen cutoff below H12" | 自述：以 `ChenEffective.GRH.alpoge_dirichlet_grh` 为唯一附加公理，Lean 4.34.1 下证明每个偶数 N ≥ 3^145000 = 素数 + (素数或两素数之积)；预算 W(N) ≥ 2.01025·M、T(N) ≤ 4.010·M、余量 0.00525·M，M=𝔖(N)N/log²N；分布水平 N^{0.497}。另有阶梯 3^180000、3^240000、3^400000、3^580000、3^1000000。还自述一个不加任何公理的阈值 3^(3^134)（loglog≈147.3）。原文："No independent comparator or alternative-kernel verification is claimed." 本席未克隆、未编译、未读 Lean 陈述。 | T5 |
| Hubbard v4（Hexagon 2610.00560） | 存在。https://hexagonmath.org/2610.00560v4 ；标注 "Primarily AI-generated text"；同时发在 aiXiv:2610.02760；Lean 源在 `sthubbar/lean-lab-preprints` | GRH 下 N ≥ exp(exp(13.375))。只是在 BS 期刊版 §5.4 里重选参数（ε(1500)<1/8349）。以 BS 期刊版 Theorems 4、5、6、7 为未形式化的假设；"No human expert has verified the transcriptions"。v1 曾因漏写 0<ε<1/63 与 N 为偶数而使结论空真，v2 更正。Remark 1 提出线性筛层级疑点（C11）。 | T5 |
| Wang（Zenodo 21453265） | 存在。"An Explicit Form of Chen's Theorem with Threshold exp(exp(29.28))"，2026-07-20，v4，附 verify_K2928.cpp | 无条件声称。本席只看了记录页，未读 PDF。 | T5 |
| Huang（exp(24274)） | 存在。GitHub `woznickiainslie141-dot/explicit-chen-c249`，描述原文 "AI-generated explicit Chen research drafts: uniform 7/8 input at exp(51046), GRH at exp(24274), and historical c=24.9"；2026-09-04 建，2026-10-07 最后推送 | 只经 GitHub API 确认存在，未读 TeX。VPS99 审出它沿用了 BS v1 的漏项，与本席对 BS v1 的核对相容。 | T5 |
| Anderson（exp(50) 限制陈氏） | 存在性仅二手：Preprints.org 202605.0735，检索摘述称 2026-05-12 发布、DOI 10.20944/preprints202605.0735.v1、未评议 | curl 与 WebFetch 均 403，未读到原文。VPS99 给出的反例本席无法独立核对。 | T6 |
| 全范围 1+2 的声称 | 未找到任何严肃声称 | — | — |

相关但非候选：
- `subfish-zhou/goldbach-lean`：Lean 形式化"充分大"的陈氏 1+2 与 Li–Liu 1+1.9，非显式阈值。
- `UyNewNas/goldbach-formalization`："1+1.75"稿的形式化，自述主定理未完成。
- arXiv:2610.30476（Guo，2026-10-21 v1，未评议）：声称初等证明无 Landau–Siegel 零点，c=1/100。若成立会改善无条件路线。
- arXiv:2602.03626（Lu–Zaman–Zhao，Math. Comp. DOI 10.1090/mcom/4268）：q ≤ 10¹⁰ 的二次特征在 σ ≥ 1−1/(5 log q) 无实零点。

### 3.7 其他必须知道的结果

1. JS 的分段结构（G1 的直接起点），GRH 下：
   - N ≥ exp(exp(5.077))：S(A,P(z)) > 1.48·U_N·N/log²N，z=N^{1/18}，故 N−p 至多 17 个素因子。参数 α=0.285、B=2.01、u₀=30、M=18、ε=1.312·10⁻²、C₁(ε)=559。计数远大于 1，所以可取 N−p ≥ 2。
   - exp(149) ≤ N < exp(exp(5.077))：素数 + 与前 21 个素数互素的平方自由数（源标签 5060cor），计数定义里写明 η≠1；K=31。
   - exp(104) ≤ N < exp(149)：同上，前 13 个素数；K=31。
   - 2 < N < exp(104)：源标签 djshehzadlem，用 Hathi–Johnston Theorem 1.5（N≥40 偶数 = 素数 + 与 30030 互素的平方自由数，无条件；经 JS 转引），η>1；K=25。
   - 所以 K=31 的瓶颈在中段 e^{104}–e^{160}。把尾部换成 1+2 不会降低 K。
   - JS 的 GRH 余项界是逐模点态界乘以模的个数（源标签 lem: bound E_pi），不经过 BS 那条有漏项的双线性引理。
2. 陈氏定理所需分布水平：BS/BJS 用 Nathanson 的不等式 π₂(N) > S(A,P,z) − ½Σ_{z≤q<y}S(A_q,P,z) − ½S(B,P,y) − 2N^{7/8} − N^{1/3}，z=N^{1/8}、y=N^{1/3}，三处筛的水平都取 √N/log^{A+1}N。GRH 把前两处的 AP 误差变成逐模 O(√N log N)；第三处（转换筛）仍靠"小导子用 GRH 点态界、大导子用大筛"的双线性估计。Patric-Lee 稿自述用水平 N^{0.497}。
3. 显式线性筛目前公开可引的只有 BJS Theorem 6。BS 作者自己写明："the main obstruction at proving Corollary 1 for smaller N can be found in the explicit version of the linear sieve"。
4. 陈氏型结果的短区间/算术级数显式版本：未找到已发表者。
5. Wikipedia "Chen's theorem" 条目（最后编辑 2025-12-23）仍写 15.85，不含 2026 年进展，不可作依据。

## 4. 与 VPS99 的 PROOF.md / COVERAGE.md 引用不一致或无法核实之处

已读 `PROOF.md`"解析尾部"一节及 `COVERAGE.md` 表尾（第 90–132 行）。

**一致、已核实：** BJS v6 Corollary 4 与 §10 的描述；BS 预印本 15.85 / 期刊 14；Sutherland 条目 4 的量词与 Rubinstein 覆盖五条；BS v1 双线性步骤漏 √(XY)；四份候选稿的 URL 可达且内容与描述相符（Anderson 除外）。

**不一致或需加限定：**
1. PROOF.md 第 36 行把"BS 期刊定理 + Dirichlet-GRH ⇒ N>exp(exp(14))"当作无保留的合成推论。但 (i) VPS99 和本席都没读到期刊版正文；(ii) 预印本证明含漏项，VPS99 在同文件第 56 行已知此事，却没回写为对这一档的保留。这一档应标为"已发表、依赖 Dirichlet-GRH、期刊版证明未核、预印本证明有已知漏项"。
2. BJS、BS 原文的阈值都是严格 ">"。简报第 2 节与 COVERAGE 若干行写"≥"或不分开闭。exp(exp(c)) 非整数，对整数 N 无实质差别，但端点表应统一。
3. PROOF.md 第 13 行"§1.3 的最后一个工作单元包含右端"：AMS PDF 403，节号无法核实；摘要支持结论。
4. PROOF.md 第 38 行对 Hubbard 稿的描述属实，但应补一句：该稿以 BS 期刊版 Theorems 4–7 为假设，继承 BS 的全部未核风险，且 v1 曾空真。
5. COVERAGE.md 第 96–114 行多处写"普通 RH 的短区间二素数和定理""已发表的短区间定理"而未在表尾给文献。本席推断是 Chirre–Hagen（123 log²x）或 Cully-Hugill–Dudek（9696 log²x）；VPS99 第 1–2 轮确实引用过 DOI 10.1007/s40993-026-00767-6。具体用了哪个常数、怎样推出"每 635,076 / 465,984 / 408,006 / 394,117 个连续偶数"，本席未核。
6. COVERAGE.md 第 94 行"2≤k≤61 由文献"：2⁶¹ < 4·10¹⁸ < 2⁶²，划分正确。
7. VPS99 全程没有把 JS 的 K=31 / K=395 用作全范围 1+k 基线，也没有提到 Patric-Lee 仓库。两者都应进入状态表。
8. VPS99 自建尾部所称"全导子 Dirichlet 零点输入"，应逐条对上 §3.5 的具体定理及适用范围（如 q≤√x、x≥4·10¹⁸）。本席未审其轮次文件，留给 A2/A3。

## 5. 访问失败或仅二手的条目

| 对象 | 情况 |
|---|---|
| AMS 上 OeS–H–P 论文页与 PDF | 403。摘要取自作者主页 |
| BS 期刊版正文（Springer） | 付费墙。只读到摘要、一句脚注、参考文献、收稿/接受日期 |
| BJS、JS 期刊版 | 未访问出版社页面；卷期页码来自 doi.org 的元数据；内容以 arXiv v6 / v3 为准 |
| Preprints.org 202605.0735（Anderson） | 403，未读 |
| Wang 的 PDF、Huang 的 TeX、Patric-Lee 的 Lean 源 | 未读正文，只读记录页/README/API 元数据 |
| Hathi–Johnston Thm 1.5、Dudek、Schoenfeld 1976、Goldston、Bennett 等 Cor 1.2 | 经引用它们的论文转述 |
| Wikipedia、Rubinstein 主页、Tao 博文、Substack | 只经 WebFetch 的摘要模型读到，引文可能有删节。联合声明本席读了全文 |
| gridbach.com | 页面无数字，纪录数字取自其 Medium 博文 |

## 6. 文件与复跑

目录 `e:\code\chen\chen-claude-team\agents\A1_foundations\`：
- `html2txt.py`：HTML 转纯文本。`python -I html2txt.py sources/X.html sources/X.txt`
- `arxiv_query.py`：按标题查 arXiv 公共 API。`python -I arxiv_query.py "title phrase"`
- `numbers.py`：报告用到的量级（浮点，仅供定位）。`python -I numbers.py`
- `sources/`：抓取的原始页面与 arXiv TeX 源（第三方数据）。关键文件：
  - `src_2211.08844v1/main.tex`（BS v1）、`src_2207.09452v6/Explicit_Chen_-_New.tex`（BJS v6）、`src_2208.01229v3/main.tex`（JS v3）
  - `src_1709.07609v3/`、`src_2003.01925v4/`、`src_1606.08616v2/`、`src_1503.05403v2/`、`src_1309.3595v3/`、`src_1708.04122v2/`、`src_2512.23534v1/`
  - `springer_BS.txt`、`sutherland_grh.txt`、`sutherland_shortgrh.txt`、`rubinstein_grh.txt`、`lean_blog_rh.txt`、`tos_bib412.txt`
  - `hexagon_2610.00560v4.txt`、`hubbard_README.md`、`zenodo_21453265.txt`、`readme_Patric-Lee_explicit-chens-theorem.md`、`patriclee_SUB12.md`、`gh_huang.json`
- 所有请求未携带任何个人信息。

## 7. 未完成

七项的陈述核对都做了。没做的：BS 期刊版正文；任何候选稿的数学审读；Patric-Lee 仓库的编译；条目 5(d) 的原文；VPS99 轮次文件里外部常数的逐一比对。
