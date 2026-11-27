# 梯形普通权的全模误差、筛积归一化与两个转换区

第七轮开始于 2026-11-26 11:26:36 UTC。该推导取 $L=\log N\ge1000$、$X=N-2$, $x=TX/(T+2)$、$h=2x/T$。$g_T$ 在 $t\le x$ 上恒为1，在 $[x,X]$ 线性降至0，以后恒为0。定义普通筛的非负原子

\[
 A_w(N-n)=g_T(n)\Lambda(n)/L,\qquad M=(x+h/2)/L,\quad \rho=ML/N=\frac{T+1}{T+2}(1-2/N).
\]

这里先保留所有正素幂，包括底素数整除 $N$ 者。对任意奇平方自由 $d\le\sqrt N$、$(a,d)=1$（含 $d=1$），令 $A_w(d;a)$ 只计 $n\equiv a\pmod d$。这种直接定义下 AP 的中心始终为 $M/\varphi(d)$，没有把 $d=1$ 的实际总数强行等同 $M$。最终若写成只保留底素数与 $N$ 互素的序列，每个 AP 的剔除至多 $\omega(N)$：对任一 $p\mid N$ 所有 $p^k$ 的权和至多 $(L/\log p)\log p/L=1$。若保留全序列，则在最终组合恒等式中全局仅扣 $\omega(N)$；下文留出的绝对常数也允许在每个 AP 中剔除。

**显式逐模误差。** 取 $K=\mathbf Q(\zeta_d),f=[K:\mathbf Q]=\varphi(d)$（$d=1$ 则为有理数域）。使用圆分 Dedekind GRH。Grenié–Molteni 式(4.3)在 $x+h$ 和 $x$ 的两个原函数做前向差，再除 $h L f$，得到主项 $(x+h/2)/(Lf)$。对指定剩余类取单元素 Frobenius 类，未分歧素幂的权正好是 $p^k\equiv a\bmod d$ 的指示。若 $p\mid d$，整条幂链的总加权不超过1，所有分歧补偿绝对值至多 $\omega(d)$。区别于对硬端点的上界，此处不用另付 $x/T$ 逼近费。原文式(4.7)直接估计同一个前向差的零和绝对值。[原作者，式(4.3)–(4.7)](https://sites.unimi.it/molteni/research/papers-pdf/44-molteni-An_explicit_Chebotarev_density_theorem_under_GRH.pdf#page=17) · [r05 独立提取原式](../006/r05.md)

写 $u=\log(T/(2\pi))$，$D=\log|\Delta_K|/f\le\log d$。零和除 $Lf$ 后的绝对值上界为

\[
\frac{\sqrt{x}}L\left[A_TD+B_T+C_T/f\right],\quad A_T=u/\pi+1.704+1.858/T,
\quad B_T=u^2/(2\pi)+(2/\pi+1.858/T)u-1.633+7.729/T,
\quad C_T=7.834+3.779/T.
\]

$-r_1$ 和 $-e n_K$ 项系数非正，已删去。其余常数 $\mathcal M_C r'_\chi$ 在差分中完全抵消；由作者引理3.3、3.10，$|\mathcal M_Cr_\chi|/f\le1.075D+17$。引理3.5的 $R'_C(\eta)$ 对 $x\le\eta\le X$ 有 $|R'_C(\eta)|/f\le\log \eta/f+\log(\eta+1)+\frac12\log((\eta+1)/(\eta-1))<2L+1$。这些都再除 $L$。从而所有误差（包括可选删去 $p\mid N$）相对 $\sqrt N$ 至多

\[
 A_T/2+(B_T+C_T)/1000+
 [1.075L/2+18+2L]/(L\sqrt N)+(\omega(d)+\omega(N))/\sqrt N.
\]

末两项用 $\omega(d)+\omega(N)\le1.5 L/\log2$ 合计小于 $10^{-200}$；当 $d=1$ 此界依旧成立。区间算术给 $T=100,1000,10000$ 时前两项分别小于 $1.311067,1.673366,2.045005$。故三个全模界依次可用 **$1.313\sqrt N,1.675\sqrt N,2.047\sqrt N$**。这一步只依赖所列零点定理和数域显式公式；$L\ge1000$ 与 $d\le\sqrt N$ 为本版常数的范围。

**何时有相同的筛积。** 所有普通筛模数 $d\mid P_N(z)$ 为奇平方自由、与 $N$ 互素，故剩余类 $a=N\bmod d$ 是单位。交集的 CRT 中心 $M/\varphi(d)$ 给 $g(d)=1/\varphi(d)$。第二普通上筛的 $q\ge z$、$q\nmid N$ 与其 $d\mid P_N(z)$ 互素，故 $g(qd)=g(q)g(d)$；可直接展开含符号的系数对 $r(qd)=A_w(qd;N)-M/\varphi(qd)$ 收费。$q\mid N$ 的真素数见证可统一并入已剔除的 $p\mid N$，余下原子若与 $N$ 互素则不可能有 $q\mid N-p^k$。不能对非单位 $a$ 套用同一 $g(d)$。因而两普通主项与同一精确 $\rho$ 相乘，逐模 AP 成本为 $K_TL^2/(U_N\sqrt N)$ 乘所付系数绝对和，普通支撑上界 $H=\sqrt N/L^\beta$ 时是 $K_TL^{2-\beta}/U_N$。

更具体地，定义 $C(z)=\prod_{2<p<z}(1-(p-1)^{-2})$、$C_\infty=C(\infty)$。严格端点有恒等式

\[
\frac{V_N(z)\log z}{U_N}=
 e^\gamma\log z\prod_{p<z}(1-1/p)\cdot\frac{C(z)}{C_\infty}\cdot\prod_{p\mid N,\ p\ge z}\frac{p-2}{p-1},\qquad
 U_N=2e^{-\gamma}C_\infty\prod_{p\mid N,p>2}(p-1)/(p-2).
\]

这也适用于转换的 $y$。若某筛额外预删 $p\nmid N$，其欧拉因子须按实际支撑补回；若局部筛的是两个类或一个非单位类，原恒等式的左侧已不是对应对象。窗口共同缩放权若乘 $0<\lambda_N\le1$，普通主项、普通逐模余项和点态最大原子同时乘 $\lambda_N$。

**点态组合。** 每个原子不超过 1。所有 $k\ge2$ 的素幂总权 $\le\pi(\sqrt N)\le\sqrt N$，因为每个底素数跨所有幂的归一总权不超过1。普通计数组合在每原子上的系数 $\le1$，故由带素幂的普通组合返回素数见证时，最多全局支付这一次。平方及小首素数等其余扣除沿两区的点态组合。若先置零所有底素数 $p\mid N$，则不再重复全局扣除同一质量。

两个转换区要对反射权 $g_T(N-p_1p_2p_3)\log(N-p_1p_2p_3)/L$ 上估。最宽的合法办法是用权 1 支配，重数、原大筛与两区主项均保持，故只有两普通主项得到 $\rho$。r03 的改进在 $W\le p_1<Y$ 上以 $\min(1,(1+\delta)W p_2p_3/h)$ 支配真权，权仅依第二列。每一个超水平集是 $p_2p_3$ 的终段，低导子素数和的左右两端仍在 $p_2\le p_3$ 内，大导子的平方范数上界保持。对固定 $p_2$ 用 $U=N/(Wp_2)$，$s=h/((1+\delta)N)$，其主三素计数上界用

\[
\sum_{p\le U}\min(1,p/(sU))=\pi(U)-\frac1{sU}\int_2^{sU}\pi(v)\,dv\quad(sU\ge2)
\]

给出同一 $\rho$，另付 $4/L+\delta/((1+\delta)(T+2))+O(1/N+55^2/(sU^2))$ 替换原有 $1+4/L$。在 $a=.093,b=.314,L\ge1000,T=1000$ 时该末项 $<10^{-30}$。此处的积性局部中心仍需按照真实的二列权、其原始主和及互素恢复相匹配。只变筛积因子不能推出三素主项共同缩放。
