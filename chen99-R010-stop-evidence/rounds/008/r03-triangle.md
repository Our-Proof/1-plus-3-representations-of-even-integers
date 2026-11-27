# 普通筛纯三角权的单端显式公式核查

本轮开始于 2026-11-26 12:07:45 UTC。独立复核 r10 的结论。设偶数 $N$ 满足 $L=\log N\ge40$，取 $X=N-2$，$d\le\sqrt N$ 为奇平方自由数，$a\bmod d$ 为约化类。令 $w(v)=(1-v/X)_+\Lambda(v)/L$，$A_d=\sum_{v\equiv a(d)}w(v)$。在相应圆分域的 Dedekind ζ 满足临界带 RH 的前提下，
\[
 |A_d-X/(2L\varphi(d))|<0.26875\sqrt N .
\]
预删去所有底素数整除 $N$ 的幂链后仍有此界。所需零点输入由圆分 ζ 的本原 Dirichlet $L$ 函数分解及普通 RH、Dirichlet GRH 给出。MIT 核验页列出了这两个精确命题及独立核验记录，本次复核使用其公开结果。[核验页第 1、4 项](https://math.mit.edu/~drew/grh/)

## 端点和显式公式

令 $K=\mathbb Q(\zeta_d)$，$f=\varphi(d)$，$D=\log|\Delta_K|/f\le\log d\le L/2$。对 $a$ 对应的单元素 Frobenius 类 $C$，普通底域为有理数域。Grenié–Molteni 的积分函数是 $\psi^{(1)}(C;X)=\sum_{v\le X}(X-v)\Lambda(v)\theta(C;v)$。换序积分直接给出该恒等式，在 $v=X$ 的原子权恰为零；即使 $X$ 是素数幂也同样成立。取式 (4.3) 的整个单端原函数，保留 $+\mathcal M_Cr'_\chi$，以 $fXL$ 除下式，
\[
 f\psi^{(1)}(C;X)=X^2/2-
 \sum_\rho\epsilon(\rho)\frac{X^{\rho+1}}{\rho(\rho+1)}
 -X\mathcal M_C r_\chi+\mathcal M_C r'_\chi+R_C(X).
\]
中心恰为 $X/(2fL)$，模一时亦然；$d=1$ 时 (2.4) 就是 ζ 的积分 Perron 恒等式，(4.3) 的留数计算可直接应用。$N-v=1$ 原来就没有权。[Grenié–Molteni，式 (2.4)、(4.3)](https://sites.unimi.it/molteni/research/papers-pdf/44-molteni-An_explicit_Chebotarev_density_theorem_under_GRH.pdf#page=16)

## 零项及小模数

引理 3.2 给 $|\epsilon(\rho)|=1$。由引理 3.10，零项除以 $\sqrt N$ 后至多
\[
 \frac1L\left(.5375D-1.0355+\frac{5.3879-.2635r_1(K)}{f}\right).
\]
当 $f\ge6$，上式至多 $.26875-(1.0355-5.3879/6)/L<.26875-.1375/L$。这里保留的负项足以吸收其余全部费用。$f<6$ 时若 $d$ 含两个不同奇质因子则 $f\ge(3-1)(5-1)=8$，若有奇质因子 $p\ge7$ 亦不可能；故只余下表，费用列取 $L=40$ 向上舍入。圆分域直接对应实际模数及约化类，同时涵盖诱导自低导子的特征。[原论文引理 3.10](https://sites.unimi.it/molteni/research/papers-pdf/44-molteni-An_explicit_Chebotarev_density_theorem_under_GRH.pdf#page=14)

| $d$ | $f$ | $\lvert\Delta_K\rvert$ | $r_1(K)$ | 零项除 $\sqrt N$ 的上界 |
|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | .102223 |
| 3 | 2 | 3 | 0 | .048843 |
| 5 | 4 | 125 | 0 | .024007 |

## 原点与其余两项

引理 3.1 给 $0\le S\le f$。临界线给 $|2-\rho|=|1+\rho|$。引理 3.3 中的范数二次倒数和除以 $f$ 后至多 $-\zeta'/\zeta(2)<1.1$，后者由 $\sum_{n\ge2}(\log n)/n^2\le (\log2)/4+\int_2^\infty(\log t)/t^2\,dt<1.1$ 得到。故引理 3.3 和 3.10 的粗界为
\[
 |\mathcal M_Cr_\chi|/f\le1.075D+17,
 \qquad |\mathcal M_Cr'_\chi|/f\le D+3 ,
\]
其中第二式用引理 3.4 和 $\log(2\pi)+\gamma-1<1.42$。第二项保留其额外的 $1/X$。引理 3.5 的原点积分绝对收敛，$\int_0^X\log u\,du=X\log X-X$。其余两项含 $S\int_1^{X+1}\log u\,du$ 和 $\delta_C(f/2)[\log(X^2-1)+X\log((X+1)/(X-1))]$。因 $X\log((X+1)/(X-1))\le2X/(X-1)<3$，得到 $|R_C(X)|/(fX)\le2L+4$。所以原函数的三项归一后绝对值之和小于
\[
 [(1.075D+17)+(D+3)/X+2L+4]/L<4.
\]
[原论文引理 3.1–3.5](https://sites.unimi.it/molteni/research/papers-pdf/44-molteni-An_explicit_Chebotarev_density_theorem_under_GRH.pdf#page=7)

## 分歧底素数、删项及余量

未分歧底素数上 $\theta(C;p^k)=1_{p^k\equiv a(d)}$；在 $p\mid d$ 上约化类指示为零，而 $0\le\theta\le1$。每个底素数的归一整条幂链至多 $\lfloor\log X/\log p\rfloor\log p/L\le1$。因此付 $\omega(d)+\omega(N)\le1.5L/\log2$ 可同时转回真实进展并预删 $p\mid N$。对 $L\ge40$，$L(4+1.5L/\log2)e^{-L/2}\$ 递减（对数导数至多 $2/L-1/2$），在 40 时小于 .00000747。因此大 $f$ 的 $.1375/L$ 余量足够，小 $f$ 的三行另加的误差同时小于 .000000187。最终获得所述严格界。返回真正素数加数时，在最终代表数下界统一扣去至多 $\pi(\sqrt X)$ 个单位质量，即每个出现高次幂的底素数一次。[原论文式 (1.1)–(1.3)](https://sites.unimi.it/molteni/research/papers-pdf/44-molteni-An_explicit_Chebotarev_density_theorem_under_GRH.pdf#page=2)

这个界适用于普通筛及其带 $q$ 的普通子序列。转换矩形的未平滑素数区间双端和仍采用其原有估计。两转换反射上权中的显式 $1/((1+\delta)N)+55^2/(2sU^2)$ 可于 $L\ge500,U\ge N^{1/3}$ 取 $10^{-100}$（此处用项目的 $\delta=.001$）；更小端点须保留对应大小。[同伴的三角权与反射公式](r10-triangle.md)

## 500 档的中位截尾与对数权

2026-11-26 12:31:36 UTC 开始独核。设 $L\ge500,\ a=.093,\ b=.3277,\ \delta=.001$，$W\le p_2<Y\le(1+\delta)W$。用 $X=N-2,\ U=N/(Wp_1),\ r=p_3/U,\ m=p_1p_2p_3$。先只看真素数加数 $p=N-m$。因 $0<r\le m/N<1$，$\log(N-m)/L\le1-\sum_{j=1}^{32}r^j/(jL)$，右侧为正。另有 $(m-2)/X\le(1+\delta)Nr/X$。置
\[
 P(r)=r\Big(1-\sum_{j=1}^{32}\frac{r^j}{jL}\Big),\qquad
 v(r)=\min\{1,(1+\delta)NP(r)/X\}.
\]
原真权同时不超过 1 及第二项，故受 $v$ 支配。$P'\ge1-(32+H_{32})/L>.927$，$P(r)\ge(1-H_{32}/L)r>.99r$（$r>0$），故 $v$ 为 $[0,1]$ 内非减函数并满足 $v(r)\ge.99r$。这一封顶保证整个半线的长列范数保持，无需在 $L$ 很大时把趋于 $1+\delta$ 的倍率支付到矩形。500 至 505 的短段原式也自动小于1。对固定 $p_1$，$v$ 的超水平集仍给 $p_3$ 的同一单端区间。[原有两列与权函数](r06.md) · [对照推导](r10-triangle.md)

对 $\ell=\log U\ge100$，以 $\theta$ 作 Stieltjes 分部，$\sum_{p\le U}p^j\log p\ge U^{j+1}/(j+1)-2U^{j+1/2}\ell^2/(8\pi)-7\cdot600^{j+1}$。除以 $\ell$ 给 $\sum p^j$ 下界；当 $1\le j\le33$ 时两个相对误差在 $\ell=100$ 已小于 .001，随后递减。与 $\sum_{p\le U}p\le U^2(1+.53/\ell)/(2\ell)$ 合用，$U\ge N^{1/3}$ 使多项式的上界系数为 $1+[1.59-.999(1.5-1/33-1/34)]/L<1+.152/L$。此处正的一次项用上界，被减的幂次用下界。[Schoenfeld 定理 10 式 (6.3)](https://www.ams.org/mcom/1976-30-134/S0025-5718-1976-0457374-X/S0025-5718-1976-0457374-X.pdf) · [一次矩估计](r10-triangle.md)

对一中两大区，每块平方上筛先施于 $p_3\ge\max(W,p_1)$ 的实际长列。展开后，对有符号模数余项一律付已核的绝对上界，主项为正的长短列加权质量乘同一正筛系数。可先用 $G_N(R)^{-1}$ 的公共上界乘这一非负质量，记正规化系数为 $K_{\rm up}>0$。之后只动正质量。取覆盖原质量的、不限整除 $N$、且允许所有素数 $2\le p_3\le U$ 的扩大和 $B^+$。在其中凡 $z\le p_1<y,\ k/8\le p_2\le k,\ p_3<W$ 的项（$k=\sqrt{N/p_1}$）均在原列之外，故可减其权之和 $D$，得到原质量 $\le B^+-D$。必要时先为零贡献的 $p_1,p_2$ 补齐整条扩大和，随后照样扣去 $p_3<W$。因 $k/8\ge y$（$\frac12(1-3b)L>\log8$）且 $W\le p_2\le k$，给定的每一对都有块，$W\le U$；$p_2=k$ 对偶数 $N$ 和这些奇素数不可能。段边界按半开方式归入单一中位块。因此主项可以整体估为 $K_{\rm up}(B^+_{\rm up}-D_{\rm lo})$。写出减项时对同一个显式 $K_{\rm up}$ 向下舍入，矩形的有符号余项仍在其原绝对界内。外层 $B^+_{\rm up}$ 中几何放大的 $1+\delta$ 继续保留；优化下界直接从实在的格中取，故无须给减项附加外层放大。[中位分箱与两类余项](r06.md) · [代码中仅从主量 ms 扣除](r06_1000.py)

具体算 $\sum_{p_3<W} p_3>.499 W^2/\log W$（上式 $j=1$，严格端点至多删去 $W$）。$\log k>150$，$\pi(k/8)\le1.256(k/8)/\log(k/8)$ 与 $j=3$ 给 $\sum_{k/8\le p_2\le k}p_2^3/k^4>.249/\log k$。所以 $D>.99\cdot.499\cdot.249(1+\delta)^{-3}\sum_{z\le p_1<y}N/[p_1\log^2 k]$。对任一半开素数箱 $[A,B)$，以 $1/(x\log x)$ 对 $\theta$ 分部并取端点左极限，倒数素数和偏离 $\log(\log B/\log A)$ 至多 $(4\log A+6)/(8\pi\sqrt A)$。在 $A\ge\exp(.093L),L\ge500$ 这小于 $2/L^2$（将左边乘 $L^2$ 后自 500 起递减）。16 箱仅用有理 $\log(v/u)$ 下界，进而 $D>.9362892984N/L^2$。相对 $\Theta=U_NN/L^2$ 的增益是该常数乘半权后 $e^\gamma/[(t_3+2.52/L_{\rm right})L_{\rm right}]$。取 $t_3=.4468$ 时，500 单点超过 .0073813679，整个 $[500,505]$ 超过 .0073090923。[分数证书及16箱各式](r03_triangle_cut.py)
