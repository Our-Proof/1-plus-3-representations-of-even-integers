# 解析文献与Lean假设

新版第3节的等差数列估计与两项素数区间估计共用`R3Literature`。调用`toCyclotomic`和`toRiemannPrime`分别得到两处输入。两者的度1零点均以`CyclotomicGMZero 1`为指标，按解析消失阶重复计数。`cyclotomicZetaProduct_one`将这个函数识别为Mathlib的黎曼ζ。GRH沿用独立参数`PrimitiveDirichletGRH`。

## 每项原始输入

|Lean字段|文献中的对象、范围与位置|
|---|---|
|`riemannFirst`|对有理数域的平凡角色取GM的式(3.4)，得到\(r=\zeta'/\zeta(2)-2\sum_\rho[\rho(2-\rho)]^{-1}+5/2\)。可在任意非平凡二次扩张中选择非单位类，使GM的中间固定域为有理数域，再取平凡角色。式(3.1)、(3.4)给出负号。同文引理3.3及式(3.5)印出的正号与(3.4)相冲突，代码使用(3.4)。[Chebotarev原文第6–8页](https://arxiv.org/pdf/1709.07609v3#page=6)|
|`riemannSecond`|GM的有理数域特例\(r'= -\zeta'/\zeta(2)+\gamma+\log(2\pi)-1\)。式(3.8)在\(-1\)的Laurent常数就是\(\zeta'/\zeta(-1)\)。§6的推论6.2之后逐项列出有理数域的值，并注明来源(3.9b)。[平滑素理想定理第19页](https://sites.unimi.it/molteni/research/papers-pdf/34-molteni-Explicit_smoothed_prime_ideals_theorems_under_GRH.pdf#page=19)|
|`riemannIntegrated`|GM式(1.3a)取\(K=\mathbb Q\)，使用同文引理3.3证明中\(-f_1^{(1)}(x)\)的对数闭式。该精确等式用于一切实数\(x>1\)，包括非整数和素数幂；§4从式(1.2)移线得到(1.3a)，原文的Mellin核在\(y=1\)取零。引理3.3定义平凡零点级数的范围为\(x\ge1\)，其另一个数值估计限定在\(x\ge3\)。由同一条实变量公式可取任意自然数\(N>1\)并可在实端点作双边割线。[式(1.2)、(1.3a)](https://sites.unimi.it/molteni/research/papers-pdf/34-molteni-Explicit_smoothed_prime_ideals_theorems_under_GRH.pdf#page=2)；[引理3.3与§4的核计算](https://sites.unimi.it/molteni/research/papers-pdf/34-molteni-Explicit_smoothed_prime_ideals_theorems_under_GRH.pdf#page=9)|
|`riemannHadamard`|GM的Hadamard乘积(3.5)的对数导数及紧接(3.6)引用的Stark常数公式。对于同一个实常数\(B\)，有\(\sum_\rho\Re(1/\rho)=-B\)，且\(\sum_\rho\Re((1-\rho)^{-1}+\rho^{-1})=\Re(\xi'/\xi)(1)-B\)。第二式在\(\xi(1)\ne0\)处对整函数取值。其通项为\(O(|\rho|^{-2})\)，第一式取实部的通项同样绝对可和。Lean的`r3PrimeXi`在1的邻域与解析延拓的标准\(\xi\)一致；式(3.3)与此规范的常数因子在对数导数中消去。[平滑素理想定理§3，式(3.3)–(3.7)](https://sites.unimi.it/molteni/research/papers-pdf/34-molteni-Explicit_smoothed_prime_ideals_theorems_under_GRH.pdf#page=7)|
|`cyclotomicClass`|对\(K=\mathbb Q,L=\mathbb Q(\zeta_d)\)，仅取奇数\(d>1\)、整数\(N>1\)、\((d,N)=1\)，共轭类取模\(d\)的\(N\)。同一组见证含分歧处的惯性群与Frobenius提升、签名\(\mathbf S\)、单位模零点权、两个留数及余项。GM§2定义惯性类平均，引理3.1、3.2和式(3.4)、(3.6)给第一留数，其他三个输入分别来自引理3.4、3.5及式(4.3)。下文细列。[Chebotarev原文§2、§3](https://arxiv.org/pdf/1709.07609v3#page=4)；[式(4.3)](https://arxiv.org/pdf/1709.07609v3#page=16)|
|`euler`|任意奇数正模数及实\(s>1\)。GM在平滑素理想定理§3式(3.1)前写出\(-\zeta'_L/\zeta_L=\sum_{n\ge1}\widetilde\Lambda_L(n)n^{-s}\)及各项的非负定义。Lean取\(n=k+1\)。[§3的Euler乘积与系数](https://sites.unimi.it/molteni/research/papers-pdf/34-molteni-Explicit_smoothed_prime_ideals_theorems_under_GRH.pdf#page=7)|
|`gmCompleted`|实\(s>1\)，原始核为\(\Re(2/(s-\rho))\)，两组Gamma项的系数分别为\(r_1+r_2,r_2\)，\(r_1+2r_2=[L:\mathbb Q]\)。GM平滑素理想定理式(3.7)以这种原始核表述，Chebotarev的式(3.11)写成临界线纵坐标形式。共享入口采用(3.7)，应用GRH以后在Lean中算出(3.11)的Poisson核。[原始式(3.7)](https://sites.unimi.it/molteni/research/papers-pdf/34-molteni-Explicit_smoothed_prime_ideals_theorems_under_GRH.pdf#page=7)；[式(3.11)](https://arxiv.org/pdf/1709.07609v3#page=13)|

## 分圆共轭类与零点指标

最终接口保留七项文献输入。原先的`riemannAtZero`已移入已证引理`r3RiemannPole_zero`。Mathlib的`deriv_riemannZeta_zero`和`riemannZeta_zero`分别给出\(\zeta'(0)=-\log(2\pi)/2\)及\(\zeta(0)=-1/2\)，相除得到完整的复数等式\(\zeta'/\zeta(0)=\log(2\pi)\)。GM在推论6.2后列出的常数提供独立对照。[GM的常数表述](https://sites.unimi.it/molteni/research/papers-pdf/34-molteni-Explicit_smoothed_prime_ideals_theorems_under_GRH.pdf#page=19)

模\(d\)所有角色取本原代表后，其L函数的乘积等于分圆域的Dedekindζ。域的绝对判别式等于全部角色的导子乘积。GM式(2.4)与引理3.2给同一Dedekindζ零点多重集上的权重，用于两个绝对收敛核。有限分歧处复用GM自身的惯性余类平均。在\(p\nmid d\)处，Frobenius对应模\(d\)的\(p\)，Lean由此推导正次幂的系数为同余指示函数。相同识别在非循环分圆Galois群上也成立。[Sutherland第19讲定理19.15及证明](https://math.mit.edu/classes/18.785/2019fa/LectureNotes19.pdf#page=10)；[Milne《Class Field Theory》V§3定理3.27](https://www.math.mcgill.ca/darmon/courses/18-19/cft/refs/milne.pdf#page=170)；[GM引理3.2](https://arxiv.org/pdf/1709.07609v3#page=7)。

`GMCyclotomicClassSource.identities`中的`first_pole`保留每个角色的(3.4)、(3.6)及引理3.1、3.2的有限Fourier平均数据；Lean对它们做线性求和。`second_pole`只取GM引理3.4的界，随后用Mathlib将\(\lvert\zeta'/\zeta(2)\rvert\)展开。`archimedean`即引理3.5中的两个实积分和边界对数项，Lean计算其原函数。`integrated`为(4.3)的复数等式，Lean积分阶梯函数、取实部，再估计各项。签名只使用引理3.1提供的区间。零点求和采用真实ζ在开临界带的解析重数。[GM式(3.4)至引理3.5](https://arxiv.org/pdf/1709.07609v3#page=6)；[GM式(4.3)](https://arxiv.org/pdf/1709.07609v3#page=16)。

## 两路调用之间实际证明的转换

零点指标的实际声明在`CyclotomicSource.lean`的`CyclotomicGMZero`。其元素为\((z,j)\)，满足\(0<\Re z<1\)、\(\zeta_L(z)=0\)与\(0\le j<\operatorname{ord}_z\zeta_L\)。同一位置的一个\(m\)重零点给出\(m\)个指标。\(\zeta_L\)在开临界带全纯且不恒为零，故其零点阶数有限。GM的\(H=\langle g\rangle\)角色分解将多重集分成不交并，因而位置相同、来源角色不同的两个零点副本能赋予不同单位模权；两个显式公式复用同一组权。平方可和性来自阶1的规范乘积。对固定\(x>1\)，光滑核的分子模为\(x^{1+\Re\rho}\le x^2\)，分母是\(\rho(\rho+1)\)；首极点的分母为\(\rho(2-\rho)\)。两个核都可按重数绝对求和。\(\Re(1/\rho)=\Re\rho/|\rho|^2\)，且\((1-\rho)^{-1}+\rho^{-1}=1/[\rho(1-\rho)]\)，解释了Hadamard两项为何可以分开作实数的无序求和。[GM规范乘积及非平凡零点](https://sites.unimi.it/molteni/research/papers-pdf/34-molteni-Explicit_smoothed_prime_ideals_theorems_under_GRH.pdf#page=7)；[GM引理3.2](https://arxiv.org/pdf/1709.07609v3#page=7)

平滑公式取\(m=1\)，Perron核为\(x^{s+1}/[s(s+1)]\)。在非平凡零点的留数具有负号、指数\(1+\rho\)和分母\(\rho(1+\rho)\)；0与\(-1\)两处贡献为\(-xr_{\mathbb Q}+r'_{\mathbb Q}\)。平凡零点\(-2k\)的贡献为\(-x^{1-2k}/[2k(2k-1)]\)，其中\(k=1,2,\ldots\)。Lean以\(n=k-1\)枚举，首项为\(-1/(2x)\)。\(\int_0^x\psi(t)dt=\sum_{n\le x}(x-n)\Lambda(n)\)，所以当整数\(n=x\)为素数幂时，此端点的权重恰为0。闭区间素数和随后在首次Abel公式中分别使用\(\psi(B)\)及\(\psi(A^-)\)，保留左右两端的跳跃。[GM式(1.2)、(1.3a)](https://sites.unimi.it/molteni/research/papers-pdf/34-molteni-Explicit_smoothed_prime_ideals_theorems_under_GRH.pdf#page=2)；[引理3.3](https://sites.unimi.it/molteni/research/papers-pdf/34-molteni-Explicit_smoothed_prime_ideals_theorems_under_GRH.pdf#page=9)

首极点符号可以直接从原文式(3.1)复算。规范乘积中的对数导数单项满足\((s-\rho)^{-1}+\rho^{-1}=s/[\rho(s-\rho)]\)。解出\(B_\chi\)再代入(3.3)，此项移至等号另一边，故在\(s=2\)为\(-2/[\rho(2-\rho)]\)。引理3.2对该核作线性加权，保留负号；另一个负号来自独立的Euler对数导数公式(3.6)。两处负号都在`GMFirstPoleSource.averaged`中。对分歧素数幂\(p^j\)，GM惯性群平均的指标为\(\tau^j u\)，其中\(u\in I_p\)，这与`cyclotomicPowerTheta`的幂次和计数顺序一致。在\(K=\mathbb Q\)和单元素共轭类的范围，(4.3)左侧系数\(|G|/|C|\)正是\(\varphi(d)\)。[GM式(2.2)–(2.4)](https://arxiv.org/pdf/1709.07609v3#page=4)；[GM式(3.1)–(3.6)](https://arxiv.org/pdf/1709.07609v3#page=6)；[GM式(4.3)](https://arxiv.org/pdf/1709.07609v3#page=16)

`r3RiemannRemainder_series`从Mathlib的两条绝对收敛对数幂级数出发，分别代入\(x^{-1}\)与\(x^{-2}\)，将两条级数逐项相减，得到\(-R^{(1)}_{1,0}(x)=\sum_{k\ge1}x^{1-2k}/[2k(2k-1)]\)。`r3GMChebyshev_one`把有理数域的GM阶梯函数识别为Mathlib的\(\psi\)。因此`toRiemannPrime`可以沿用\(C=\Re(\zeta'/\zeta)(-1)\)，取复数显式公式的实部便得到实变量割线所需的等式。同一个构造器相减两个Hadamard级数，消去\(B\)，并调用`r3PrimeXi_logDerivative`对\(\xi'/\xi(1)\)的计算。

`toCyclotomic`使用这同一平滑公式在整数处的值。非平凡分圆类的次项估计、八个Poisson采样点、0.26975和0.27来自本项目的Lean推导。此文件不引入额外数值证书。
