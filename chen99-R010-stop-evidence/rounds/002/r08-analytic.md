# 路线 08　短区间自适应素数锚的余项预算

分支开始于 2026-11-26 10:32:35 UTC。输入为首轮区间见证引理、路线 05 的算术级数余项、路线 06 的逐点验收条件。目标是为每个给定偶数 N 在靠近 N 的短区间找到可用素数 p。以下为可复用的充分条件及对特定分布定理的适用性检查，未延长覆盖区间。

## 一个可逐点核查的不等式

设 N≥10 为偶数，8≤Y≤N，取 I=(N−Y,N−2]，于是 n∈I 时差 m=N−n 满足 2≤m<Y。记 X=Y−2，z=Y^(1/3)，并设 P 为小于 z 且不整除 N 的全部素数之积。对 d|P 定义

$$
r_d=\sum_{n\in I,\ n\equiv N\bmod d}\Lambda(n)-X/\varphi(d),
\qquad V_N(z)=\prod_{q\mid P}(1-1/(q-1)).
$$

取任一组下筛权，支撑于 d|P、d<D，满足对每个 m 有 Σ_{d|m} λ⁻_d≤1_{(m,P)=1}。定义

$$
G^- =\sum_d\lambda_d^-/\varphi(d),\qquad
R=\sum_d|\lambda_d^- r_d|,
$$

以及需从冯·曼戈尔特权重扣除的确切上界

$$
H=\sum_{k\ge2,\ p^k\in I}\log p+
   \sum_{p\in I,\ p\mid N}\log p .
$$

以素数 p 为锚的合法表示个数为 C(N,Y)，这里包括所有 p∈I 且 1≤Ω(N−p)≤2。逐项相加下筛不等式便得

$$
\boxed{\quad (\log N) C(N,Y)\ \ge\ X G^- - R-H.\quad}
$$

确实，去除 H 后余下的每个 n 都是素数 p 且 p∤N，故 (N−p,N)=1。过筛的 m 已去除所有小于 z 的素因子，若 Ω(m)≥3，则 m≥z³=Y，违背开端的严格不等式。该论证 包含重因子，并以 m≥2 排除 1。故每个 N 上的严格正性足以给出存在；权重 log p≤log N 给出计数式。H≤√N (log N)²/log 2+log N，因为 k≤log₂N、每个 k 的底数最多 √N 个，且相异 p|N 的 log p 总和至多 log N。若 Y≤N/2，后一和实际为零。

若有显式下界 G⁻≥V_N(z)(f(s)−δ)，则可承受的 R 为

$$
R < (Y-2)V_N(z)\big(f(s)-\delta\big)-H,
\qquad s=\log D/\log z.
$$

这给出了有限 N 的输入格式。固定远离 2 的 s>2、取 δ 充分小，通常预算的尺度是 Y V_N(z)，去掉 N 的局部因子后为 Y/log Y。若使用无权素数计数，标准主项还带有 1/log N 的因子。这个渐近尺度不能代替上面的有限不等式。经典一维筛在 0<s≤2 有 f(s)=0；在 2<s≤4 有 f(s)=2e^γ log(s−1)/s，所以即使 s 刚超过 2，容许的余项仍随 s−2 缩小。[Cai–Lu，引理 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa91/aa9142.pdf#page=2) [Bordignon–Johnston–Starichkova，命题 13](https://arxiv.org/html/2207.09452v6#S2)

## 哪个层级能留下正主项

在这个只靠因子大小排除三因子的设计中，z=Y^(1/3) 给出 s=3 log D/log Y。标准下筛函数出现正值的条件是 **D>Y^(2/3)**，有限余项还需另付。仅假定一个形式层级 D=N^(1/2) 时，Y=N^θ、θ<3/4 的确会使 s>2。可是在长度 N 的分布定理上相减两个端点，将得到约 N/(log N)^A 的已知误差上界，对任何固定 A、固定 θ<1，其量级超过短窗的 Y/log Y。由全长估计不能直接得到所需的长度 Y 尺度。[Perelli–Pintz–Salerno，式 (1)、(2)](https://www.numdam.org/item/ASNSP_1984_4_11_4_529_0.pdf#page=2)

Perelli–Pintz–Salerno 的 1984 年主定理是逐短区间端点、对模数求和的 Λ 余项结果。在 Y=N^θ、3/5<θ≤1 下，其层级为 D=N^(θ−1/2)/(log N)^B，右端尺寸为 Y/(log N)^A。尽管对固定 θ>3/5，H 的粗界已小于 Y/log Y，实际层级仍给

$$
 s=3-\frac{3}{2\theta}
       -\frac{3B\log\log N}{\theta\log N}
 <\frac32<2 .
$$

因此这个具体的短区间定理不能使直接线性下筛的主项为正。即使假设局部层级达到 D=√Y，也仅得到 s=3/2。更深的带权筛或直接控制锚与小差分解之间的相关性，是不同的输入；上式没有为所有短区间方法设定不可能界。[Perelli–Pintz–Salerno，主定理及式 (3)](https://www.numdam.org/item/ASNSP_1984_4_11_4_529_0.pdf#page=3)

已有短区间陈氏定理确实能对每个充分大的偶数产生自适应锚。Cai–Lu 的窗口是以 N/2 为中心，半宽 U=N^0.972，同时限制 p 和 P₂。他们给出的表示数下界为 0.001 C(N)U/(log N)²，C(N)>0。论文以“充分大”陈述起点，且其中心窗口不能直接当成上述靠近 N、余数小于 Y 的窗口。该定理没有提供本项目中段的数值端点。[Cai–Lu，1999，主定理](https://matwbn.icm.edu.pl/ksiazki/aa/aa91/aa9142.pdf#page=1)
