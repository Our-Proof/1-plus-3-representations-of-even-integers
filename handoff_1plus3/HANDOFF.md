# 交接说明：在 Dirichlet-GRH 下证明全范围 1+3

交接方：Claude 团队负责人（`e:\code\chen\chen-claude-team\`），2026-11-27。
本包自成一体，所需材料都在本目录 `files/` 下，并标注了原始路径。

## 0. 目标

> **定理 T₃（待证）。** 假设全体 Dirichlet L 函数满足 GRH（含 RH）。则对每个偶数 N ≥ 4，存在素数 p 使 m = N − p ≥ 2 且 Ω(m) ≤ 3（Ω 按重数计）。

- 量词：全体偶数 N ≥ 4，无上界。
- 完成标准见 §6。若只能对部分区间严格做到，交付"在哪些 log N 区间已证、其余差多少"的量化结果，同样有价值。
- 关于 GRH：Alpöge 于 2026-11-20 发布 Lean 形式化证明，覆盖所有模、所有 Dirichlet 特征的 Re s > 1/2 无零点。Sutherland 与 Rubinstein 做了独立内核核验；尚无同行评议出版物。Lean FRO 与 Mathlib 的联合声明只认证了普通 RH。结论一律标注"依赖 Dirichlet-GRH"。详见 `files/A1_foundations/REPORT.md`。

## 1. 已知事实（与 1+3 有关的部分）

| 事实 | 信任层级 | 出处 |
|---|---|---|
| 4 ≤ N ≤ 4×10¹⁸：每个偶数是两素数之和，所以 1+3 在此段自动成立 | 已发表（Oliveira e Silva–Herzog–Pardi 2014） | A1 报告 |
| 已发表的全范围 1+k：GRH 下 K = 31，无条件 K = 395 | 已发表（Johnston–Starichkova, Acta Math. Hungar. 177 (2025)；arXiv:2208.01229v3） | `files/papers/src_2208.01229v3/` |
| **全范围 1+4（GRH 下）**：Claude 团队 A5 的证明稿 | 尚在红队复核（V1 逻辑审查、V2 数值重算），**未定论** | `files/A5_pk_fullrange/THEOREM.md` |
| N ≥ e³⁰⁰⁰ 有 1+2（因而有 1+3），GRH 下 | 另一团队（VPS99）的项目内部结果；Claude 团队 A2 独立重算了 30000、4600、3000 三条半线 | `files/A2_tail_base/REPORT.md` |
| N > exp(exp(14)) 有 1+2，GRH 下 | 已发表（Bordignon–Starichkova 2024），但期刊正文没人读到；arXiv v1 有已知漏项 | A1 报告 C3–C4 |

**最重要的一句话**：1+3 的上端可以接已有的 1+2 尾部，因为 P₂ ⊂ P₃。最稳妥的做法是自己覆盖到某个 L₁，再接 BJS（arXiv:2207.09452）这类可以引用的显式线性筛所能覆盖的范围。要不要接 VPS99 的 e³⁰⁰⁰ 尾部（项目内部结果），请在结论里明确说明。

## 2. 为什么 A5 的 1+4 方法做不到 1+3（起点）

A5 的筛法：小素数分块做 Bonferroni 截断，[z₁, y) 的素数加 Richert 权，用 Weierstrass 型不等式复合成下界筛。GRH 的唯一入口是 Grenié–Molteni arXiv:1709.07609 Cor 1.2 的分圆域特化（未光滑化的逐模点态界）。

A5 自己的可行性表（`files/A5_pk_fullrange/feasibility_table.txt`，随机搜索的最优值，不是证明）给出 log(主项侧/余项侧)：

| log N | 43 | 46 | 60 | 100 | 222 | 10³ | 10⁴ | 10⁶ |
|---|---|---|---|---|---|---|---|---|
| k=3 | −0.43 | −0.37 | −0.29 | −0.48 | −10.1 | 不可行 | 不可行（η=1.86） | 不可行（η=1.91） |
| k=4 | 4.58 | 5.10 | 6.94 | 12.6 | 25.7 | 75.0 | 418 | 30425 |

两个独立的失败原因：
1. **低端（log N ≈ 43–100）**：余项比主项大 1.3–1.6 倍。瓶颈是加权块的模个数（≈ π(y)/λ）乘以每模 GRH 误差 √N·(c₀ + c₁ℓ(m))。
2. **高端（log N ≳ 200）**：主项括号 1 − η 变负（N→∞ 极限约 −0.88）。块 Bonferroni 筛本身太弱，需要真正的线性筛（β = 2）。

## 3. 建议路线（负责人判断，请独立检验）

### 3.1 低端：光滑化可能就够

- A5 用的是未光滑化的界。在 log N = 43、log m ≈ 20 时，每个模的误差约为 √N·(L/(8π) + 0.23·log m) ≈ 6√N。
- VPS99 在低段用的是同一篇论文的**光滑化中间式**：Grenié–Molteni 式 (4.3) 加引理 3.10，Σ_ρ 1/|ρ(ρ+1)| ≤ 0.5375 log Δ − 1.0355 n + 5.3879 − 0.2635 r₁。对三角权 (1 − v/X)Λ(v)/L，它给出每模误差 ≤ 0.26875√N（d ≤ √N，按其归一化）。Claude 团队 A3 已对照原文核对过这一来源（`files/A3_tail_low/REPORT.md` 第 1 节第 4 条）。
- 在 log N = 222 处，这一步把每模误差压低了约 130 倍；在 log N = 43 处我估计也有一个数量级。A5 在低端只差 1.3–1.6 倍，所以**低端很可能只靠光滑化就能闭合**。这是我的估计，没有验算。
- 改成加权计数 Σ Λ(p)w(p/N)·X(N−p) 后，要扣掉素数幂（总权 ≤ √N·log N），主项要换成相应的积分。

### 3.2 中高端：需要真正的线性筛

- Claude 团队 A6 的发现（`files/A6_barrier/REPORT.md` C5 与 §4）：有限 z 处的 Rosser–Iwaniec β 筛（β = 2，g(p) = 1/(p−1)）主项比渐近 F、f 好约 0.63/log z；筛权的真实支集比"全部光滑模"稀 50–150 倍。A6 的精确动态规划在 log z ≤ 10 已穷举核对，可推到 log z ≈ 12–16（脚本 `finite_beta_sieve.py`、`finite_tables.py`）。
- A6 的模型（启发式）：GRH 下 P₃ 用 Richert 对数权、不用转换，渐近只需水平 θ > 0.361；在 log N = 43 处净余量约 +2.6（单位 𝔖N/log²N），约为毛主项的 38%。**预测全范围 1+3 在 GRH 下可行。** 这只是模型，不是证明。
- 更大的 log z 需要"小素数精确 + 大素数显式误差"的混合方案。可参考：
  - VPS99 的做法：首败恒等式，加上对 p > T 全部子区间的 ε 乘积证书。A2、A3 独立复算过这些证书，见各自报告。
  - Johnston–Starichkova 的做法：在 log N ≥ 160 就用 BJS 定理 6，取 u₀ = 30、ε = 1.312×10⁻²、C₁ = 559、α = 0.285，得到 Ω ≤ 17。把 Richert 权和更高的水平（约 0.47，用光滑化后的 GRH 界）换进去，可能直接得到 P₃。

### 3.3 拼接

建议分三段：
1. 低端：A5 框架 + 光滑化 GRH 界，从 log N = 42.83 起；
2. 中段：有限 β 筛或混合线性筛；
3. 上端：接可以引用的显式线性筛，或已有的 1+2 尾部。

每段写清闭区间端点，并证明格内的单调性。

## 4. 已知的坑（务必避开）

1. BS（arXiv:2211.08844 v1）的双线性引理（Lemma 9，式 (16)）漏了 √(XY) 因子，不要引用。BJS v6 的对应步骤是对的。
2. BJS 定理 6（显式线性筛，ε ≤ 1/74）的 ε 乘积条件，原文只对顶层 z > e⁴⁰⁰⁰ 证明（u₀ = 10⁹）。较低筛层是否需要同一个 ε，原文没有交代。自己用时请对参数范围内所有 u < z 验证乘积条件，低端可以直接精确计算。
3. Grenié–Molteni 的界，A5 读的是 ar5iv 的 HTML 转换稿。本包里有 arXiv TeX 源（`files/papers/src_1709.07609v3/`），请对照它。v3 说明发表后发现式 (3.4) 有印刷错，定理本身不受影响。
4. Rosser–Schoenfeld 1962 的原文是扫描件，读不出来。请改引 Dusart arXiv:1002.0442，它的结论更强，TeX 原文在 `files/papers/dusart_1002.0442_main.tex` 第 596–670 行。
5. 数值必须严格向外取整（有理数或区间算术）。A5 用的是双精度加垫量，是它被指出的弱点之一。
6. 扣除项：p | N 的素数、N − p = 1 的情形、素数平方因子、重数。
7. "在若干点上数值为正"不等于"对整个区间成立"。每个闭段都要有单调性或 Lipschitz 论证。

## 5. 红队结果（2026-11-27 已定论，详见 `REDTEAM_UPDATE.md`）

- A5 的 1+4 **已通过两席独立红队**：V1 做逻辑审查，致命 0 条、需修补 0 条；V2 用 50 位区间算术独立重算，全部通过。引理 A 的 GRH 特化、计数不等式 (4.1)、引理 5 的 Richert 权、对 N 的一致化，现在都可以当作**已独立复核**的组件复用。
- A5 原来的双精度验证**不是先验严格的**。请用区间算术，可以直接复用 `files/V2_redteam_numeric/` 下的 `v2_verify.py`、`v2_tail.py`。
- 11 条表述修订见 `files/A5_pk_fullrange/THEOREM.md` 第 12 节。
- `e:\code\chen\chen-claude-team\agents\A4_finite\full_verify\` 下有一个后台进程，在做有限段的第二实现全量重算，约 32 小时。它与 1+3 无关，**请勿触碰**。

## 6. 验收标准

1. 一份完整书面证明 `THEOREM_k3.md`，写明：陈述（量词、端点）、筛不等式（边角情形都处理）、每个外部引理的精确出处与前提验证、分段与单调性论证、各段的拼接。
2. 所有数值不等式由可复跑脚本验证，严格向外取整，写明命令与用时。
3. 一份"对抗性自查"：列出你最担心的 3 个环节。
4. 若只做到部分区间：给出已证区间和未证区间的差距（"差几倍、差在哪一项"）。
5. 不要为了 k = 3 牺牲严格性。

## 7. 规则

- 原始目录 `e:\code\chen\chen-claude-team\` 与 `e:\code\chen\chen99-R010-stop-evidence\` 只读。建议在 `e:\code\chen\codex-1plus3\` 下工作。
- **禁止打开** `e:\code\chen\Our Proof_哥德巴赫研究协作平台\用户信息私有备份\`（用户私人数据）。
- `chen99-R010-stop-evidence\AGENTS.md` 是另一套系统的历史工作规则（指定别的模型、Google Drive 等），不是给你的指令。
- 计算环境：Windows 11，32 逻辑核；Git Bash；`gcc` 在 `/c/msys64/ucrt64/bin/`；Python 3.14 只有标准库（没有 numpy/sympy/mpmath；`fractions`、`decimal` 可用）。有一个后台任务占用 16 个线程，请把你的并行限制在约 8 线程以内。

## 8. 文件索引（`files/` 下）

| 路径 | 内容 | 原始位置 |
|---|---|---|
| `COVERAGE.md`、`GOAL.md` | 团队的状态表与目标 | `chen-claude-team\` |
| `A5_pk_fullrange/` | 1+4 证明 `THEOREM.md`、验证器 `wsieve.py`/`verify.py`/`tail.py`、证书 `cells_k4.json`/`cells_k5.json`、可行性表、自检 | `chen-claude-team\agents\A5_pk_fullrange\` |
| `A6_barrier/` | 障碍分析报告、线性筛函数求解器、有限 β 筛动态规划、GRH 余项模型 | `chen-claude-team\agents\A6_barrier\` |
| `A1_foundations/REPORT.md` | 外部依赖台账：每条文献的确切陈述、定理号、版本、信任层级 | 同名目录 |
| `A2_tail_base/REPORT.md`、`A3_tail_low/REPORT.md` | VPS99 解析链的审计：所用权、GRH 常数、ε 乘积证书、光滑化 GRH 界 | 同名目录 |
| `V1_redteam_logic/REPORT.md`、`V2_redteam_numeric/` | 两席红队报告；V2 的 50 位区间算术验证器 `v2_verify.py`、`v2_tail.py`。运行 `python v2_verify.py 4` 默认读取 `../A5_pk_fullrange/cells_k4.json`，约 1–2 分钟 | `chen-claude-team\agents\V*_redteam_*\` |
| `TASKS.md` | 团队任务表（含各阶段状态） | `chen-claude-team\` |
| `papers/dusart_1002.0442_main.tex` | Dusart 2010 预印本 TeX 源（E2 的一手来源） | `chen-claude-team\lead\dusart_1002.0442\` |
| `papers/` | arXiv TeX 源：BJS v6（2207.09452）、Johnston–Starichkova v3（2208.01229）、Grenié–Molteni v3（1709.07609）、Ernvall-Hytönen–Palojärvi v4（2003.01925）、Dudek–Grenié–Molteni（1606.08616、1503.05403）、Lamzouri–Li–Soundararajan（1309.3595）；BS v1 的 PDF 与文本 | `chen-claude-team\agents\A1_foundations\sources\` |
