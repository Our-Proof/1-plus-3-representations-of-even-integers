# A finite Chen sieve under Dirichlet–GRH

Let \(N\) be even, \(L=\log N\) and \(X=N/2\). All logarithms are natural. We assume GRH for the primitive Dirichlet \(L\)-functions, including \(\zeta\). The goal on a closed cell \(a\le L\le b\) is to prove the existence of a prime \(p\) with \(m=N-p\ge2\) and \(\Omega(m)\le2\), with prime factors counted with multiplicity. The numerical coverage and replay commands are in [COVERAGE.md](COVERAGE.md).

## 1. Explicit inputs

Put \(a_t=(1-t/N)\Lambda(t)\mathbf1_{(t,N)=1}\) for \(1\le t<N\). For odd \(d\) coprime to \(N\) write \(A_d=\sum_{d\mid N-t}a_t\). For \(L\ge42.83\) and \(d\le N^{3/5}\) the progression estimate used here is
\[
\left| A_d-\frac{X}{\varphi(d)}\right|
\le \sqrt N\left(\max\{6.254,\;0.5375\log d\}+\frac{L}{800}\right).
\tag{1}
\]
For \(d>1\) apply the integrated Chebotarev formula to the singleton \(N\bmod d\) in \(\mathbb Q(\zeta_d)/\mathbb Q\). The conductor–discriminant formula gives \(\log|\Delta|\le\varphi(d)\log d\). The normalized zero sum is at most \(0.5375\log d-1.0355+5.3879/\varphi(d)\). The last two terms have nonpositive sum when \(\varphi(d)\ge6\). For the remaining odd moduli \(3,5\), \(0.5375\log5+5.3879<6.254\). The terms beyond the main and zero terms are bounded by \(2B_0+7,\ (\log d+4)/N,\ 3L+3\), with \(B_0\) the bound on the normalized zero sum. The ramified or removed prime-power chains add at most \(L(\omega(d)+\omega(N))\le(8/5)L^2/\log2\). Their combined cost is at most \(3L^2+10L+30\). The ratio of this cost to \(L\sqrt N\) falls below \(1/800\) at \(L=42.83\) and decreases thereafter. These are the terms in the integrated progression estimate for the \(1+3\) calculation, with the modulus retained in the bound. [Grenié–Molteni, equations (2.4), (4.3) and Lemmas 3.1–3.5, 3.10](https://arxiv.org/abs/1709.07609v3)

For \(d=1\) apply the integrated formula for \(\psi\). Under RH,
\(\sum_\rho|\rho(\rho+1)|^{-1}\le2\sum_\rho\Re(1/\rho)=2+\gamma-\log(4\pi)<1\).
The equality follows from the Hadamard derivative of \(\xi(s)\) at \(s=0\), with its real part zero at a nonzero point on the critical line. The lower-order terms in \(\psi_1(N)/N\) and the removed prime-power chains cost less than the same \(3L^2+10L+30\). [Integrated formula for \(\psi\), equation (13)](https://arxiv.org/html/2312.05628v4)

For real \(x\ge2657\) we use \(|\theta(x)-x|\le\sqrt{x}\log^2(x)/25\). For \(u\ge\log(24.4)\), the error in \(\sum_{p\le e^u}1/p-\log u-B_1\) is at most \(\rho(u)=3u e^{-u/2}/25\), where \(B_1\) is the prime harmonic constant. Hence the reciprocal mass in a closed logarithmic interval \([u,v]\) is at most \(H(u,v)=\log(v/u)+\rho(u)+\rho(v)\). The lower endpoint can be taken by a left limit. [Lee–Nosal, Theorem 1.2(3) and Corollary 1.3(5)](https://arxiv.org/html/2312.05628v4)

For short bins with \(8\le u\le v\) the code also uses the smaller error when available from partial summation of \(\theta\) with weight \(1/(x\log x)\). Its two endpoints and the integral give
\[
\left|\sum_{e^u<p\le e^v}\frac1p-\log(v/u)\right|
\le\frac{u e^{-u/2}+v e^{-v/2}+(v-u)(u+1)e^{-u/2}}{25}.
\]
In the integral, \((t+1)e^{-t/2}\) decreases for \(t\ge u\). This estimate also holds with the left endpoint taken by a left limit.

Write \(P(x)=\sum_{p\le x}p\). For \(x=e^t,\ t\ge8\), partial summation of \(\theta\) starting at \(e^8\) gives
\[
\frac{1+1/(2t)+1/(2t^2)}{2t}-\frac{t e^{-t/2}}{15}-8\cdot10^6e^{-2t}
\le \frac{P(e^t)}{e^{2t}}
\le\frac{1+1/(2t)+13/(20t^2)}{2t}+\frac{t e^{-t/2}}{15}+8\cdot10^6e^{-2t}.
\tag{2}
\]
The main integral is \(\int u/\log u\,du\). With \(t=\log x\), the derivative of \(x^2(1+1/(2t)+k/t^2)/(2t)\) is \(x/t+(k-1/2)x/t^3-(3k/2)x/t^4\). The choices \(k=1/2,13/20\) bracket \(x/\log x\) for \(t\ge8\). The upper endpoint and integrated \(\theta\)-error together contribute at most \(x^{3/2}\log x/15\). The initial terms, bounded using \(P(e^8)\le e^8(e^8+1)/2\), contribute less than \(8\cdot10^6\). The right side of (2) decreases for \(t\ge8\).

## 2. Finite Rosser weights

Fix a rational step \(h>0\). Each odd prime \(p\) has cost \(j(p)=j\) when \(e^{(j-1)h}<p\le e^{jh}\). A squarefree \(d\) is visited in strictly decreasing prime order from integer capacity \(k\). Each accepted prime spends its cost \(j\). The upper weight tests \(k>3j\) at odd steps and the lower weight uses the same test at even steps. A failed test discards the full prefix and its descendants. An accepted \(d\) receives weight \(\mu(d)\). The lower root is used with capacity at least the largest prime cost. The unchecked steps have sufficient capacity by this condition or by the preceding checked step. In either weight the support lies in \(d\le e^{kh}\) with \(k\) the root capacity.

For a given element of the sequence, complete inclusion–exclusion over its available small primes gives the unsieved indicator. A prefix first discarded in the upper weight has odd length. The sum over its descendants in complete inclusion–exclusion is either \(-1\) or 0. For a prefix first discarded in the lower weight, the corresponding values are \(1\) and 0. The two weights therefore give pointwise upper and lower bounds.

For \(0\le g(p)<1\), let \(V=\prod(1-g(p))\) and let \(V^\pm(k)=\sum_d\lambda_d^\pm(k)\prod_{p\mid d}g(p)\). With the old product over primes smaller than \(p\), put \(T^+=(V^+-V)/V\) and \(T^-=(V-V^-)/V\). When adding \(p\) of cost \(j\), a checked upper branch contributes to \(T^+(k)\) by updating it to
\[
\frac{T^+(k)+g(p)T^-(k-j)}{1-g(p)}.
\]
When this branch fails the numerator is \(T^+(k)+g(p)\). The lower update at a valid state has numerator \(T^-(k)+g(p)T^+(k-j)\). The recurrences use nonnegative terms and their values increase with each \(g(p)\). We bound them with the all-odd-prime density \(g(p)=1/(p-1)\). This works for all choices of primes deleted from the product, including the divisors of \(N\).

Primes in one bin have the same cost. Taking \(r\) primes of that bin in any decreasing chain gives the elementary symmetric polynomial of degree \(r\) in their densities. This groups the recurrences into bin shifts. The accepted branch thresholds are \(k\ge(2\lfloor(r-1)/2\rfloor+3)j+1\) on the upper side, and \(k\ge(2\lfloor(r-2)/2\rfloor+4)j+1\) on the lower side when \(r\ge2\). On the lower side the single shift has threshold \(j\). A first failed upper branch gives a constant contribution at the preceding accepted threshold and until \(k>(r+2)j\). These are the thresholds implemented in [finite.py](finite.py).

The prime table is exact through \(e^{18}\), or through \(e^{19}\) when selected in the verifier. Above it, \(\theta\) bounds the count in a log bin and the reciprocal mass bounds from §1 apply. Converting the harmonic mass to \(\sum 1/(p-1)\) costs at most \(\sum_{n>e^u}1/(n(n-1))\le e^{-u}/(1-e^{-u})\). For the upper bounds on elementary symmetric polynomials one may use \(e_r(g)\le(\sum g)^r/r!\). For a subset with \(g(p)\le g_{\max}\), its survival factor has lower bound \(\exp(-\sum g/(1-g_{\max}))\). The code handles small primes by exact individual factors. It counts the supported moduli with the same shifts and with binomial coefficients of the bin counts.

## 3. Ordinary sieve and the conversion budget

Fix \(z=e^{Zh}\) and \(y=e^{Yh}\) with \(z<y\) and \(zy^3>e^b\). Let \(S(\mathcal A_q,z)\) be the weight of elements \(m=N-t\) divisible by \(q\) that have no odd prime divisor \(\le z\). Write \(S(\mathcal A,z)\) when \(q=1\). Start with
\[
S(\mathcal A,z)-\frac12\sum_{z<q\le y}S(\mathcal A_q,z)-\sum_{q>z}S(\mathcal A_{q^2},z).
\tag{3}
\]
These sums over \(q\) use primes. A nonsquarefree \(m\) that survives the small sieve gives a nonpositive coefficient. A surviving \(m\) with at least four distinct prime factors must have at least two of them \(\le y\), by \(zy^3>N\), and also has a nonpositive coefficient. A remaining false positive is a triple of distinct primes \(q<r<s\), each \(>z\), with zero or one prime \(\le y\). Its coefficient in (3) is respectively 1 or \(1/2\). We remove the total weight of these triples for which \(t=N-qrs\) is prime. We also charge all proper prime powers \(t\) and \(m=1\). The result is a lower bound for the desired prime-plus-\(P_2\) weight.

Use \(g_N(p)=\mathbf1_{p\nmid N}/(p-1)\) and \(V_N(z)=\prod_{3\le p\le z}(1-g_N(p))\). Let \(v\) be the all-prime lower bound for \(V_N(z)\). Equation (1) applies to the lower sieve in (3), and to each upper sieve in the two subtractions whose full modulus is \(qd\) or \(q^2d\). For the square terms the local factor at \(q^2\) is \(1/(q(q-1))\) when \(q\nmid N\). A bin's main term uses the upper bound from §2 and its progression cost uses the number of supported moduli times (1). The program minimizes each upper bound over its available capacities. When the full modulus has log bound \(kh\), its progression cost per term in units \(XV_N(z)\) is at most
\[
\frac{2e^{-a/2}}{v}\left(\max\{6.254,0.5375kh\}+b/800\right).
\tag{4}
\]
Moduli sharing a prime with \(N\) have zero true contribution and zero local density.

At the square cutoff \(Q=e^{h\lfloor k_{\max}/2\rfloor}\), the remaining \(q>Q\) use the fact that \(m\) is odd. Summing \(m/N\) over odd multiples of \(q^2\) costs at most \(N/(4q^2)+1\) per \(q\le\sqrt N\). The proper prime powers \(t\) each lie in a chain rooted at \(p\le\sqrt N\) and each chain contributes at most \(L\). Thus the \(+1\) costs, the proper prime powers, and \(m=1\) together cost at most \(3L\sqrt N\). The resulting lower bound, in units \(XV_N(z)\), is the switch budget printed by [ordinary.py](ordinary.py).

### Signed grouping for the ordinary subtractions

For a fixed \(q>z\), write the moduli of the upper sieve as \(q^jvc\), where \(j=1\) or \(2\). Here \(c\) is supported on the small prime block \(P_0\) in §7. First remove from the sequence the powers with prime root in \(P_0\). The deletion costs at most \(|P_0|L\) for the whole sifted sum for this \(q^j\), since the weight is nonnegative and each removed chain has total weight at most \(L\). On the remaining sequence, imprimitive extensions from \(u\mid c\) to \(c\) agree whenever \(u\) is the conductor on the small block. As in (14), their coefficients sum to \(A_{v,u}/\varphi(q^jv)\). The principal character is included in this grouping, with its term \(X\) subtracted at every modulus.

For clarity the progression estimate needed here is an absolute average over characters. Let \(M=q^jvu\), let \(\chi\) run over the characters modulo \(M\), and put
\[
T(\chi)=\sum_{\substack{n\le N\\(n,NP_0)=1}}\Lambda(n)(1-n/N)\chi(n),
\]
where in the coprimality condition \(P_0\) denotes the product of its primes. Then
\[
\frac{1}{\varphi(M)}\sum_{\chi\bmod M}|T(\chi)-\mathbf1_{\chi=\chi_0}X|
\le \sqrt N\left(\max\{6.254,0.5375\log M\}+\frac{L}{800}\right).
\tag{15}
\]
To bound a primitive contribution, use the explicit formula for the kernel \(N^s/[s(s+1)]\). Write \(B_\chi=\sum_\rho 1/|\rho(\rho+1)|\), with the sum over its nontrivial zeros. For the completed logarithmic derivative, subtract its value at \(s=2\) in the Hadamard expansion. At \(s=0\) the zero differences cost at most \(2B_\chi\), since \(|2-\rho|=|1+\rho|\) under GRH. At \(s=-1\) they cost at most \(3B_\chi\). The gamma logarithmic derivative at these positions has finite-part differences of magnitude at most 1 by its recurrence. For the principal primitive character one also removes the rational terms of \(\xi'/\xi\), whose finite-part differences have magnitude at most 3. Using \(|L'/L(2,\chi)|<2\), the contributions at \(0,-1\) and the other trivial zeros are bounded together by
\[
L+10+2B_\chi+N^{-1}(L+10+3B_\chi)+2N^{-2}.
\]
Each omitted or imprimitive prime chain costs at most \(L\). Averaging \(B_\chi\) over the primitive characters inducing those modulo \(M\) gives the normalized zero sum of the cyclotomic field in §1, because its Dedekind zeta function is the product of these primitive \(L\)-functions. With \(|P_0|\le16\) and \(\log M\le3L/5\), the total terms beyond the nontrivial zeros are bounded by \(3L^2+30L+50\). Its ratio to \(L\sqrt N\) is decreasing from \(L=42.83\), where it is less than \(1/800\). This proves (15) for the moduli used here. [Grenié–Molteni, equations (2.4), (4.3) and Lemmas 3.1–3.5, 3.10](https://arxiv.org/abs/1709.07609v3)

For fixed \(v,u\), the grouped terms form a subset of the characters modulo \(q^jvu\). Sum (15) over all of them, so the progression charge is multiplied by \(\varphi(u)|A_{v,u}|\). Its normalized absolute mass uses \(W_E\) and the positive bin recurrences of §7, now including the \(v=u=1\) seed. For a candidate Rosser capacity, \(q^jvu\) never exceeds the old upper bound on \(q^jd\). The principal term is unchanged. Thus the cost in (4) uses the folded mass in place of the support count, with the charge for the deleted chains added. The minimum over the two rigorous ordinary estimates is used for each bin. [Implementation](ordinary.py)

## 4. Converted sequence and principal contribution

Let \(\delta=1/1000\) and \(\eta=1/100\). The product majorant is
\[
W(t)=\frac{t}{\delta}\int_0^\delta\mathbf1_{t\le e^u}\,du .
\tag{5}
\]
For an optional integer \(J\ge0\) define \(c=\lfloor10^{28}\log 2\rfloor/(10^{28}b)\), \(s_i=1-2^{-i}\) and
\[
W_*(t)=(1-Jc)W(t)+c\sum_{i=1}^J s_i W(t/s_i).
\tag{6}
\]
The implementation uses a directed lower endpoint for \(\log 2\) in \(c\). For \(0<t<1\) we have \(W_*(t)\ge t\log(N(1-t))/L\). Indeed, above each \(s_i\), \(\log(1-t)\le-i\log2\). The coefficients in (6) are nonnegative and add to 1. For products in the support, \(0\le W_*(t)\le W(t)\le t\mathbf1_{t\le e^\delta}\).

Divide the one-medium \(q\) window into disjoint logarithmic intervals \([u,v]\) with endpoints interpreted so that each \(q\) is counted once. Write \(B=e^{b+\delta}\) and \(Y=\log y\) in this section. In a piece with lower endpoint \(u\), the two primes \(>y\) can both be at most \(\sqrt{B/e^u}\), or one can be at most that cutoff and the other above it and at most \(B/(e^u y)\). Both cannot exceed the short cutoff. Count these two product families with ordered variables and coefficients \(1/4\) and \(1/2\), respectively. For the zero-medium triples take the analogous short cap \(\sqrt{B/y}\) and long cap \(B/y^2\). Their coefficients are \(1/6\) for all three short and \(1/2\) for two short with one designated long. These are the exact multiplicities on distinct triples. If \(B\le y^3\) there are no zero-medium triples in the support. Each designated third variable, including the third variable of the all-short family, is extended with a plateau weight \(G(\log s)\). The original log interval \([A,U]\) is the plateau of height 1. The linear ramps of width \(\eta\) connect this plateau to 0 on either side.

Each family has nonnegative weights \(W_*(qrs/N)G(\log s)\) times its coefficient, with the prime factors restricted to be coprime to \(N\). Divisibility is applied to the integer \(N-qrs\), including for products introduced by the majorant. For a prime \(t=N-qrs\le z_s\), charge at most \(L z_s\) for all the original triples. Each such \(t\) gives at most one sorted triple. Every other relevant prime \(t\) survives the upper sieve at \(z_s<y e^{-\eta}\). The conversion cost is bounded by that upper sieve on the extended sequences, multiplied by \(L\), plus \(L z_s\).

In the principal character term, a product \(m\) contributes the local density \(\mathbf1_{(d,Nm)=1}/\varphi(d)\). For fixed \(m\), apply the upper Rosser bound for this density. Its survival factor is at most \(V_N(z_s)\) times \((q-1)/(q-2)\) if the distinguished medium prime \(q\) lies below \(z_s\). Only that prime can lie below \(z_s\), by the condition on \(z_s\) and the ramps. Use the normalized gap bound of §2. The ratio \(V_N(z_s)/V_N(z)\) is bounded by the all-prime interval product multiplied by the correction for the omitted divisors of \(N\). For an exact prime window the worst correction is attained by the longest initial group of eligible primes with product \(\le e^b\). Beyond the exact table we use \(\log\) of the correction at most \((b/\log z)/(z-2)\).

For the sharp distinct triples with cutoff \(M\), fix \(q,r\) and put \(U_r=M/(qr)\). Their triangular mass over \(s\in(r,U_r]\) is
\[
\frac{M}{qr}\frac{P(U_r)-P(r)}{U_r^2}.
\tag{7}
\]
On each \(q,r\) log bin, use (2) at a lower bound for \(\log U_r\), and subtract the lower moment at the left endpoint of the \(r\)-bin divided by an upper bound for \(U_r^2\). This is uniform in the bin. Multiply by the two harmonic masses. When \(q,r\) lie in the same bin, their strictly ordered reciprocal mass is at most half the square of the bin mass. Apply this procedure with \(M=e^\delta N\) and with each \(M=s_i e^\delta N\) in (6). Express the results in units \(X/L\), which multiplies the \(M/(2\log M)\) units by \((M/N)^2 L/\log M\), including the change of triangular weight. The same-bin medium-prime factor is bounded using its bin's lower prime endpoint. An integer subdivision of the prime-mass bins preserves all three sieve cutoffs and leaves the weights unchanged.

For ramp extras, the log of the designated third prime lies in a strip of width \(\eta\) outside a plateau endpoint. The upper strip can be omitted when its endpoint is already the maximum allowed by the product and lower bounds on the other two primes. Bound each strip by its reciprocal mass times the reciprocal mass of the \(q\) window. The \(r\)-sum in (7), without a lower endpoint subtraction, is bounded by the right side of (2) at \(\log y\). All repeated factors of the sharp families use a prime \(>y\). Charge at most \(6b/(y-1)\) in units \(X/L\) before the factor \(e^{2\delta}\). This follows by summing \(1/p^2\) over \(p>y\), bounding the number of choices of the third factor by \(e^\delta N/p^2\), and allowing three repeated pair positions. For the strips and repetitions the extra small-prime correction is at most \((z-1)/(z-2)\). This gives the principal contribution in [spectral.py](spectral.py).

## 5. Character remainder

For \(d\) coprime to \(N\) use character orthogonality for the class \(N\bmod d\). Each nonprincipal character is induced by a primitive nonprincipal character \(\chi\) of conductor \(f\mid d\). Write \(\phi(u)=G(u)/u\) and \(\widehat\phi(v)=\int \phi(u)e^{ivu}\,du\). On \(\Re s=1/2\), the explicit formula for the third prime sum is obtained from
\[
\sum_n\Lambda(n)\chi(n)n^{-s}\phi(\log n)
=-\sum_{\rho}\int\phi(u)e^{(\rho-s)u}\,du
 -\sum_{\rho_{\rm triv}}\int\phi(u)e^{(\rho_{\rm triv}-s)u}\,du.
\tag{8}
\]
This is the contour shift of \(-L'/L(s+w,\chi)\int\phi(u)e^{wu}\,du\) from \(\Re(s+w)>1\). The test function has positive compact support and its transform decays quadratically in the imaginary direction on bounded vertical strips, since \(\phi'\) has bounded variation. The horizontal edges can be taken at heights avoiding the zeros, using the completed Hadamard logarithmic derivative. On a left line \(\Re(s+w)=-2j-1/2\) the functional equation bounds the logarithmic derivative by a logarithm of the height and \(j\). The transform decays exponentially there as \(j\to\infty\). GRH makes the nontrivial zero terms in (8) equal to \(-\widehat\phi(\gamma-\Im s)\), counted with multiplicity.

With \(t=A-\eta\), the bounds on the absolute transform are
\[
|\widehat\phi(v)|\le
\min\left\{\log\!\frac{U+\eta}{t},\;\frac{2}{A|v|},\;
\frac{4/(\eta t)+5/t^2}{|v|^2}\right\}.
\tag{9}
\]
They follow from the integral, the total variation of \(\phi\), and the total variation of \(\phi'\), respectively. In the first variation, \(\phi\) increases to \(1/A\) and then decreases to zero. For the second, the four derivative jumps contribute at most \(4/(\eta t)\). The variation on the three smooth pieces is bounded by \(5/t^2\). The implementation uses the exact sum of the jump magnitudes and smooth-piece variations in this last bound.

Take \(\alpha=7/10\). The completed Hadamard logarithmic derivative and GRH give
\[
\sum_\gamma\frac{\alpha}{\alpha^2+(v-\gamma)^2}
\le \frac12\log(f(|v|+4))+6.
\tag{10}
\]
The real part of the Hadamard constant cancels by evaluating the completed logarithmic derivative on the critical line away from a zero, where the functional equation makes that real part zero. At \(1/2+\alpha+iv\), the \(\Re L'/L\) term is at most \(-\zeta'(6/5)/\zeta(6/5)<5.1\). This last bound follows from \(\zeta(\sigma)\ge1/(\sigma-1)\) and the unimodal sum bound \(\sum_{n\ge2}(\log n)n^{-\sigma}\le1/(\sigma-1)^2+1/(e\sigma)\). The series for \(\Gamma'/\Gamma\), cut at \(M=\lceil|(6/5+\kappa+iv)/2|\rceil+1\) for parity \(\kappa\), gives \(\Re\Gamma'/\Gamma\le2+\log(|v|+4)\). Together with the completed conductor factor this proves (10).

For an interval centered at \(v\) of radius \(r\) the count is at most \(c(r)(\log(f(|v|+4))+12)\), where \(c(r)=(\alpha^2+r^2)/(2\alpha)\). Use a central radius \(r\) and successive intervals of width \(\ell\) on each side. For \(n\ge1\), let \(x_n=r+(n-1)\ell\) and let \(m_n\) be the bound from (9) at \(x_n\). Write \(m_0=\log((U+\eta)/t)\). The zero contribution on the line \(s=1/2+i\tau\) is bounded by
\[
A_*(\log d+\log(|\tau|+4)+12)+B_*,
\tag{11}
\]
where \(A_*=c(r)m_0+2c(\ell/2)\sum_{n\ge1}m_n\) and \(B_*=2c(\ell/2)\sum_{n\ge1}m_n\log(1+x_n+\ell/2)\). The program uses three choices of \((r,\ell)\), sums through 512 and bounds the \(v^{-2}\) tails by their integrals. The trivial zeros cost at most \(m_0 e^{-t/2}/(1-e^{-2t})\). The prime squares cost \(H(t/2,(U+\eta)/2)/2\). The remaining prime powers cost at most \(7e^{-t/10}\), by extracting \(e^{-t/10}\) from \(n^{-k/2}\) for \(n^k\ge e^t\) and summing \(n^{-2k/5}/k\) over \(n\ge2,\ k\ge3\). Primes dividing \(Nd\) cost at most \((b+\log d)e^{-t/2}/t\). These additions turn (11) into an upper bound for the absolute third-variable prime sum.

The Mellin transform of (5) is
\[
\widehat W(s)=\frac{e^{\delta(s+1)}-1}{\delta(s+1)^2},\qquad
|\widehat W(1/2+i\tau)|\le
e^{3\delta/2}\min\left(\frac1{|3/2+i\tau|},\frac2{\delta|3/2+i\tau|^2}\right).
\tag{12}
\]
Transforming (6) multiplies the bound by at most \(1-Jc+c\sum s_i\), since a scaled term contributes \(s_i^{1+s}\widehat W(s)\). Mellin inversion factors each family into three prime sums on \(\Re s=1/2\) with outside factor \(\sqrt N\).

For a short window with upper prime bound \(Q_i\) and reciprocal mass at most \(H_i\), the character mean square of its sum is at most \((1+Q_i/(2d))H_i\). Orthogonality reduces the mean square to the sums in each residue class. Cauchy–Schwarz applies in each residue class, since the odd primes in it are spaced by at least \(2d\) for odd \(d\). A second bound keeps the diagonal \(H_i\) and bounds the off-diagonal by
\[
\frac{2}{d}\sum_{p\text{ in the window}}\left(\sqrt{Q_i/p}-1\right).
\]
Indeed, for a given smaller \(p\), its larger companions have \(p'=p+2dm\) with \(m\ge1\). The sum of \(1/\sqrt{p'}\) over them is at most \((\sqrt{Q_i}-\sqrt p)/d\) by comparison with the integral of the decreasing function \(x^{-1/2}\). To bound the sum of \(\sqrt{Q_i/p}-1\), multiply the reciprocal prime mass in each half-unit log bin by the maximum of \(\sqrt{Q_i p}-p\) in the bin. The latter attains its unconstrained maximum at \(p=Q_i/4\). This yields a mean square of the form \(H_i+B_i/d\) using the smaller of the two off-diagonal coefficients. Use Cauchy–Schwarz over characters for the two short sums and the supremum from (11) for the third. For a family the original-spacing form of the remainder on modulus \(d\) has upper bound
\[
\sqrt N\; \sqrt{H_1H_2}\,
\sqrt{\left(1+\frac{Q_1}{2d}\right)\left(1+\frac{Q_2}{2d}\right)}\; T,
\tag{13}
\]
times its coefficient, where \(T\) integrates the prime bound against (12) with measure \(d\tau/(2\pi)\). The bound for \(T\) is affine in \(\log d\) with nonnegative coefficients. Integrate on \(|\tau|\le1\), \(1<|\tau|\le2/\delta\), and \(|\tau|>2/\delta\). For the last two intervals use \(\log(|\tau|+4)\le\log|\tau|+4/|\tau|\). The constant \(3.14<\pi\) bounds the normalizing factor after pairing the two half lines.

To sum (13), majorize its product of square roots by \(1+(\sqrt{Q_1}+\sqrt{Q_2})/\sqrt{2d}+\sqrt{Q_1Q_2}/(2d)\). The three support moments \(C_\sigma=\sum_{d>1,\lambda^+(d)\ne0}d^{-\sigma}\) for \(\sigma=0,1/2,1\) use the positive bin shifts from §2. Modulus 1 has no nonprincipal contribution. For \(\sigma=1/2,1\), a bin ending at log \(b_j\) uses \(p^{-\sigma}\le e^{(1-\sigma)b_j}/(p-1)\) and the same elementary symmetric bounds. Its extra state tracks the \(d^{-\sigma}\)-weighted rounded cost of \(d\), which bounds \(\log d\). When adding \(r\) primes from bin \(j\), add \(rj\) times the incoming support mass to the incoming cost moment before multiplying by the bin coefficient. For \(\sigma=0\) bound the weighted log moment by \(khC_0\). Finally multiply by \(L\), divide by \(XV_N(z)\), and use \(L/\sqrt N\le a e^{-a/2}\). Subtract the principal contribution, this remainder, and the \(z_s\) endpoint from the ordinary budget. A strictly positive resulting lower bound proves the cell.

## 6. Two smooth prime sums

For each product family one may place a plateau with ramps on the middle prime as well as on the last variable. Use the same plateaux as in §4, with the middle ramp of width \(\eta_r\). This preserves the upper bound on the sharp sequence. The middle ramp must remain above \(z_s\), as must the original last-variable ramps. Leave the smallest variable as a sharp prime window.

The additional main term comes from the two strips of the middle window outside its original plateau. Write \(H_{\rm strip}\) for the sum of the harmonic bounds over those strips and \(t_s\) for the last-variable logarithmic lower endpoint including its ramp. For the terms in the middle strips, fix the first two primes \(q,r\) and use \(U_r=e^\delta N/(qr)\). When the last prime is present, \(U_r\ge e^{t_s}\). Equation (2) and its decreasing upper bound give the first moment of that prime after division by \(U_r^2\). In units \(X/L\), the new mass is at most
\[
2b e^{2\delta} H(q_{\rm lo},q_{\rm hi})H_{\rm strip}\,
\operatorname{P}_{\rm up}(t_s)\frac{z-1}{z-2}
\]
times the family coefficient, where \(\operatorname{P}_{\rm up}\) denotes the right side of (2). The final ratio bounds the possible local exception at the smallest prime. An upper strip beyond the maximal product cutoff is empty and contributes zero. Multiply by the same upper Rosser factor and volume ratio as the principal term in §4.

For both smooth prime sums the bound from (11) and the accompanying terms has the form \(C+D\log d+F\log(|\tau|+4)\) with nonnegative coefficients. Use the product of these two bounds in the Mellin integral, and apply the character mean square only to the smallest prime. Its factor is at most \(H_q^{1/2}(1+\sqrt{Q_q/(2d)})\). Integration of the product requires the second moment of \(\log(|\tau|+4)\) against the majorant in (12). Put \(M=2/\delta\) and \(B_M=\log M\). After taking out \(e^{3\delta/2}\), upper bounds for the three positive-half-line integrals are
\[
\begin{aligned}
I_0&=\tfrac53+B_M,\\
I_1&=\tfrac23\log5+\tfrac12 B_M^2+4(1-1/M)+B_M+1+2/M,\\
I_2&=\tfrac23(\log5)^2+\tfrac13 B_M^3+16+B_M^2+2B_M+2
 +(4B_M+2)/M+16/(3M^2).
\end{aligned}
\]
Indeed, for \(\tau\le1\) use \(\log5\). For \(1\le\tau\le M\) use \(\log\tau+4/\tau\) and the kernel \(1/\tau\). The two terms beyond \((\log\tau)^2\) in the square contribute at most 16. On the last interval integrate the square against \(M/\tau^2\). Pair the half lines and divide by \(2\pi\) as in §5. The resulting coefficients of \(1,\log d,(\log d)^2\) are nonnegative. The second log moment can therefore be bounded by \(kh\) times the first. For each family the program chooses between the complete bounds for one or two smooth sums, including the new principal charge when it selects two.

## 7. Signed grouping of the small prime factors

Choose a block \(P_0\) of small odd primes in whole sieve bins through \(z\). Every prime variable in the product families, including their ramps, exceeds the largest prime in the block. For a fixed \(N\) let \(E=\{p\in P_0:p\nmid N\}\). Write a supported modulus as \(d=vc\), where every prime of \(c\) lies in \(E\) and every prime of \(v\) exceeds the block. Moduli meeting \(N\) have zero progression term and zero local principal contribution. For a fixed prefix \(v\), the tail \(\lambda_{vc}\) is the signed Rosser rule starting at the remaining capacity and the parity of the prefix. The primes of \(v\) precede the whole small block, so this rule is independent of their values once the capacity and parity are given.

The characters modulo the squarefree \(c\) factor over its primes. The product of the primes at which the character is nonprincipal is its conductor \(u\mid c\). On each of the three prime variables, extending that character from \(u\) to \(c\) leaves its value unchanged. Sum the weights for those extensions before taking absolute values:
\[
A_{v,u}=\sum_{\substack{c\mid\prod_{p\in E}p\\u\mid c}}\frac{\lambda_{vc}}{\varphi(c)}.
\tag{14}
\]
The ordinary character coefficients on \(v\) still have denominator \(\varphi(v)\). For fixed \(v,u\) the sum is over characters modulo \(v\) and primitive characters modulo \(u\). Together they are a subset of the characters modulo \(vu\), with the total principal character excluded. Applying the corresponding mean-square bounds over all characters of \(vu\) therefore multiplies (13), or the bound of §6, by \(\varphi(u)|A_{v,u}|\). For \(v=u=1\) the remainder is zero.

Let \(W_E=\prod_{p\in P_0\setminus E}(1-1/(p-1))\). The ordinary volume satisfies \(V_N(z)\ge v_{\rm lo}/W_E\), where \(v_{\rm lo}\) is the all-prime lower bound. The normalized support moments thus use \(W_E\varphi(u)|A_{v,u}|(vu)^{-\sigma}\) in place of \(d^{-\sigma}\). The removal inequality in §10 permits computing (14) with all primes in \(P_0\) at once, with a common integer denominator \(\prod_{p\in P_0}(p-1)\). Visit the capacities in increasing order and add the signed contributions of newly accepted divisors. The first log moment uses the sum of the rounded prime costs, which is at least the log modulus after multiplication by \(h\). Large-prime bins then act by the same positive shifts as in §5. For the empty prefix the all-prime sum omits \(u=1\), so the principal term does not enter the remainder. [Signed grouping implementation](folded.py)

## 8. Arithmetic and replay

The parameters, exact comparisons, and interval endpoints are rational or integer. [bounds.py](bounds.py) carries endpoints on the \(10^{-28}\) grid, rounds with integer operations, and encloses decimal logarithms and exponentials with their adjacent representable values. Floating-point conversion is used only to print labels. The cover driver checks exact equality of adjacent cell endpoints and demands a positive lower margin on every cell. Each command runs in one Python process.

## 9. Quadratic weight at both endpoints

The optional quadratic weight replaces \(a_t\) by \(\Lambda(t)(t/N)(1-t/N)\mathbf1_{(t,N)=1}\) and sets \(X=N/6\). The pointwise Chen inequality (3), the local densities, and the Rosser weights are the same. Only the ordinary progression estimate, the switched weight, and the elementary terminal charges change.

### Ordinary progression estimate

For a primitive character \(\chi\), the Mellin kernel is \(N^s/((s+1)(s+2))\). The pole at \(1\) contributes \(X\) for the principal character. Under GRH the nontrivial zero term in absolute value is at most \(\sqrt N B_\chi^{\rm quad}\), where
\[
B_\chi^{\rm quad}=\sum_\rho\frac1{|(\rho+1)(\rho+2)|}.
\]
For \(\alpha=193/100\), the denominator at \(\rho=1/2+i\gamma\) is at least \(\gamma^2+15/4\ge\gamma^2+\alpha^2\). Thus the sum is at most \(1/\alpha\) times the real Hadamard zero sum evaluated at the real point \(\sigma=1/2+\alpha=243/100\). For the characters modulo \(M\), count the zeros of the inducing primitive functions with multiplicity. Their union is the zero multiset of the Dedekind zeta function of \(K=\mathbb Q(\zeta_M)\). Write \(n=\varphi(M)\). The conductor–discriminant bound \(\log|\Delta_K|\le n\log M\) and \(\zeta'_K(\sigma)/\zeta_K(\sigma)\le0\) give
\[
\frac1n\sum_{\chi\bmod M} B_\chi^{\rm quad}
\le \frac1\alpha\left[
\tfrac12\log M+\frac{1/\sigma+1/(\sigma-1)}{n}
+\tfrac12\log\frac{\sigma}{2\pi}-\frac1{4\sigma}
\right].
\tag{16}
\]
For the archimedean contribution, \(\psi(x)\le\log x-1/(2x)\) follows by the trapezoid inequality for the convex function \(1/(x+t)\) and the series for \(\psi=\Gamma'/\Gamma\). A real place then contributes at most \(\frac12\log(\sigma/(2\pi))-1/(2\sigma)\) and a complex place contributes at most \(\log(\sigma/(2\pi))-1/(2\sigma)\). This yields the stated per-degree bound. Its value is below \(-23/40\). [Grenié–Molteni, equation (3.11)](https://arxiv.org/abs/1709.07609v3)

For odd \(M\) we have \(\varphi(M)\ge\sqrt M\), prime power by prime power. The pole coefficient divided by \(\alpha\) is less than \(3/5\). For \(M\ge3\), the function of \(u=\log M\) obtained from (16) is bounded by the increasing function
\[
\frac{50}{193}u-\frac{115}{386}+\frac35 e^{-u/2}.
\]
At \(M=1\) the pole coefficient alone is less than \(3/5\). Consequently one can use the maximum of \(3/5\) and this displayed function at the upper log modulus. For a factored modulus \(q^jvu\) in an ordinary subtraction, instead evaluate the exponential using the lower bound on \(\log(q^j)\). Put the \(\log(q^j)\) part and the constant into a nonnegative fee per supported term, and multiply the remaining \(50/193\) by the first rounded log-cost moment for \(vu\). This permits a smaller folded charge than evaluating every term at the maximum level. The count and moment use the common recurrence of §5 and the head data of §7. The same grouping works for the lower Rosser weights with the corresponding parity. There the sifted weight only decreases when the prime powers from the head block are removed, so the progression estimate for the pruned sequence suffices. For that lower sum the bound \(B^{\rm quad}(M)\le 3/5+(50/193)\log M\) also allows a first-moment charge.

The contour shift uses the explicit formula as for (8), here with the extra rational kernel. The trivial zero at \(0\), if present, has cost \(1/2\). The poles at \(-1,-2\) require the finite parts of \(L'/L\). Subtracting the completed Hadamard logarithmic derivative at \(s=2\) bounds their zero differences by \(5B_\chi^{\rm quad}\) and \(4B_\chi^{\rm quad}\), respectively. Indeed \(|2-\rho|=|1+\rho|\) and \(|2+\rho|/|1+\rho|\le5/3\). The finite-part changes of the gamma logarithmic derivative have magnitude at most \(1\) by the recurrence of \(\psi\), and those of the two rational terms for the principal primitive character have magnitude at most \(3\). Including \(|L'/L(2,\chi)|<2\), the total terms beyond the main term and nontrivial zeros are bounded by
\[
1+\frac{L+7+5B_\chi^{\rm quad}}{N}
  +\frac{L+7+4B_\chi^{\rm quad}}{N^2}+2N^{-3}.
\]
At \(-1\) and \(-2\), the \(L+1\) parts allow a coincident trivial zero of multiplicity one. Farther left the cost is bounded by the geometric sum starting at \(N^{-3}\). Removing imprimitive Euler factors and powers of primes dividing \(N\) or the block \(P_0\) costs at most \((L/4)(\omega(M)+\omega(N)+|P_0|)\). A chain contributes at most \(L/4\) because the quadratic weight is at most \(1/4\). Averaging and using \(\log M\le3L/5\) bounds everything beyond the zero sum by \(3L^2+30L+50\). Before charging the progression bound in units \(\sqrt N\), use the directed extra coefficient \((3b^2+30b+50)e^{-a/2}\) on a whole cell. A character average also bounds the absolute progression error by orthogonality, so the same estimate works before and after signed grouping.

For the elementary tail in the square subtraction, the samples on odd multiples of \(q^2\) have spacing \(2q^2/N\) on \([0,1]\). On each side of a largest sample, compare the value with the integral over the step toward that sample, using unimodality. All steps are disjoint. The sum is at most \(N/(12q^2)+1/4\). The main fraction divided by \(X=N/6\) is still \(1/(2q^2)\), and the maximum \(1/4\) also applies to the proper prime powers and the unit complement. In the converted endpoint \(p\le z_s\), the quadratic factor is at most \(p/N\). The total endpoint cost in units \(XV_N(z)\) is at most \(6b z_s^2/(e^{2a}v_{\rm lo})\).

### Converted main term and Mellin integral

Write \(x=qrs/N\), and let \(H_J=\sum_{j=1}^J1/j\). On the interior \(0<x<1\) use
\[
W_J(x)=x(1-x)\left(1-\frac1b\sum_{j=1}^J\frac{x^j}{j}\right)
\]
as the majorant for \(x(1-x)\log(N(1-x))/L\), using the Taylor series for \(-\log(1-x)\) and \(L\le b\). Set \(W_J=0\) outside \([0,1]\). It is nonnegative if \(H_J<b\), vanishes at the product boundary, and needs no expansion to products \(qrs>N\). The splitting and sifting multiplicities in §4 apply with \(\delta=0\).

To bound the principal mass, put \(P_k(v)=\sum_{p\le v}p^k\), \(t=\log v\), and \(d_k=(k+1)t\). For \(k\ge1\) and \(t\ge8\), define
\[
M_{k,c}(t)=\frac{1+1/d_k+2/d_k^2}{d_k}+\frac c{d_k^4},
\qquad
E_k(t)=\frac{1+2k/(2k+1)}{25}\,t e^{-t/2}
       +2e^{-(k+1)(t-8)}.
\]
Then \(P_k(v)/v^{k+1}\) is bounded below by \(M_{k,6}-E_k\) and above by \(M_{k,8}+E_k\). Differentiating \(v^{k+1}M_{k,c}(\log v)\) brackets \(v^k/\log v\) from below for \(c=6\) and from above for \(c=8\), since \((k+1)t\ge16\). Apply partial summation to \(\vartheta\) with test function \(v^k/\log v\) and the bound in §1. The endpoint and integral of its error give the first term of \(E_k\). At \(e^8\) the sum over all integers bounds the initial prime moment by \(e^{8(k+1)}\). The endpoint and antiderivative initial values together are less than another \(e^{8(k+1)}\), giving the second term. [Lee–Nosal, Theorem 1.2(3)](https://arxiv.org/html/2312.05628v4)

For fixed \(q,r\), take \(U=N/(qr)\). The normalized full last-prime moment over \(s\le U\) is \(B_1(U)-\sum_{j=1}^J B_{j+1}(U)/(bj)\), where \(B_k(U)=P_k(U)/U^{k+1}-P_{k+1}(U)/U^{k+2}\). Insert the lower and upper bounds in the appropriate directions. The resulting upper envelope decreases in \(\log U\). For the first three principal inverse powers of \(\log U\), the successive differences of reciprocal powers of \(k+1\) decrease with \(k\). For the fourth, the leading coefficient \(8/2^4-6/3^4\) exceeds every coefficient subtracted with weight \(1/(bj)\), since those coefficients are at most \(6/3^4\). All four coefficients left after subtraction are positive because \(H_J/b<1\). The error terms are positive and decreasing as well. Thus the upper envelope can be taken at the lower endpoint for \(\log U\) in each \(q,r\)-bin.

For the subtraction from \(s\le r\), retain the primes up to the lower endpoint \(r_0\) of the bin. Write \(x_0=r_0/U\). Their quadratic moment is bounded below by \(x_0^2 A-x_0^3 B\), with \(A\) the lower bound for \(P_1(r_0)/r_0^2\) and \(B\) the upper bound for \(P_2(r_0)/r_0^3\). This polynomial has no interior minimum on a positive interval. Take the smaller of its two directed endpoint values, then use zero if this value is negative, and multiply by \(1-H_J/b\). The harmonic masses of \(q,r\) and the factor \(6b\) give the final mass. The ramps use the quadratic full prime moment without the logarithm discount. Repeated-factor charges use the pointwise bound \(W_J\le1/4\).

On \(\Re s=1/2\) the Mellin transform is
\[
K_0(s)-\sum_{j=1}^J\frac{K_j(s)}{bj},
\qquad K_j(s)=\frac1{(s+j+1)(s+j+2)}.
\]
For \(1\le j\le4\), put \(R_j=K_j/K_0\). Expanding in \(\tau^2\) gives \(\Re R_j\ge |R_j|^2\) and \(\Re R_j\ge R_j(1/2)=15/((2j+3)(2j+5))\). For the first difference the coefficient of \(\tau^2\) in the numerator is \(j(4-j)\), and the constant is positive. For the second, both the \(\tau^4\) and \(\tau^2\) coefficients are positive for these four \(j\). With \(C=H_J/b\) and \(U_0=\sum_{j=1}^J R_j/(bj)\), Cauchy–Schwarz gives \(|U_0|^2\le C\Re U_0\). It follows that
\[
|1-U_0|\le 1-(1-C/2)\sum_{j=1}^J\frac{R_j(1/2)}{bj} \qquad (J\le4).
\]
For larger \(J\) we use \(1+H_J/b\). To integrate the remaining \(K_0\), bound its absolute value on \([0,32]\) at the left endpoints of intervals of width \(1/64\), and the factors \(\log^j(4+\tau)\) at the right endpoints, \(j=0,1,2\). Beyond 32 use \(|K_0|\le\tau^{-2}\) and \(\log(4+\tau)\le\log\tau+4/\tau\). The upper moments are \(0.800239960,\ 1.603971914,\ 3.613189351\) before the \(1/\pi\) factor. The remainder calculation in §5–7 applies with these moments and the new normalization. [Directed quadratic weights and moments](smoothing.py)

## 10. Conductor weights and the middle-prime spacing bound

### Removing primes from a signed conductor sum

Fix a prime set \(E\) and any signed sieve coefficients. For conductor \(f\) let \(A_f^E\) be the sum of \(\lambda_d/\varphi(d)\) over eligible \(d\) divisible by \(f\). A fixed outer prefix can be included by using (14) in place of the full coefficient. If \(p\in E\), then for \(p\nmid f\) the coefficient after deleting \(p\) is \(A_f^{E\setminus\{p\}}=A_f^E-A_{pf}^E\). Let \(F\) be nonnegative with \(F(pf)\ge F(f)/p\). Since
\[
\frac{p-1}{p}\ge 1-g(p)=\frac{p-2}{p-1},
\]
the weight \(\varphi(pf)F(pf)\) is at least \((1-g(p))\varphi(f)F(f)\). The triangle inequality applied to each pair \(f,pf\) therefore gives
\[
(1-g(p))\sum_f\varphi(f)|A_f^{E\setminus\{p\}}|F(f)
\le \sum_f\varphi(f)|A_f^E|F(f).
\tag{17}
\]
The same argument applies when both sums exclude \(f=1\). For \(F(f)=f^{-\sigma}\), \(0\le\sigma\le1\), the hypothesis holds, including if a nonnegative rounded log-cost factor is included. Iterating (17) proves the volume-discounted all-prime bound used in §7. One may use full bins through 47 if the last such bin ends at or below the ordinary cutoff \(z\).

### Bounding the sharp middle-prime sum

For the middle prime \(r\), write the character mean-square norm of its sum as \(\|\cdot\|_2\), using measure \(1/\varphi(d)\) over the relevant characters. Denote \(\sqrt{H_r}\) and \(\sqrt{B_r}\) by \(r_0,r_1\), and bound the norm by \(r_0+r_1/\sqrt d\), as in §5. Let \(P_r(d,\tau)\) denote the bound from the explicit formula for a smoothed version of that sum. For the sharp sequence, the difference from the smoothed version is confined to the two ramp strips. On a strip \(A\le r\le U\) the spacing bound is \(H(1+(U-A)/(2d))\) for the squared norm because the odd primes in one class are at least \(2d\) apart. Adding the two strip norms gives \(e_0+e_1/\sqrt d\). Thus the sharp norm is also at most \(P_r+e_0+e_1/\sqrt d\). For the smoothed sequence itself take \(e_0=e_1=0\) and \(r_0,r_1\) from the entire enlarged window.

In either case an upper bound for the middle norm is
\[
\max(r_0,e_0)+e_1/\sqrt d+\min(r_1/\sqrt d,P_r).
\tag{18}
\]
The sharp variant leaves the original principal term unchanged. Include the long-prime bound and the positive Mellin measure in the charge. Write \(J_\sigma\) for their integral and normalized conductor sum with weight \(d^{-\sigma}\), and \(K_\sigma\) for the corresponding quantity with the factor \(P_r\) included. For either exponent \(\sigma=0,1/2\) from the first variable, the last term of (18) costs at most
\[
\min\{r_1 J_{\sigma+1/2},\,K_\sigma,\,
            (r_1 J_{\sigma+1/4}K_{\sigma+1/4})^{1/2}\}.
\]
For the third term use \(\min(A,B)\le\sqrt{AB}\) and apply Cauchy–Schwarz with measure weighted by \(d^{-\sigma-1/4}\). The same support recurrence gives the extra moments \(1/4,3/4\). The code minimizes over the complete charges for a sharp or a smoothed middle variable, including all extra principal terms in the latter case.

### Exact regrouping on the first cells

At low levels enumerate the actual squarefree Rosser support. For each \(d\) with nonzero coefficient, add the directed integer approximation of \(\lambda_d/\varphi(d)\) to every divisor \(f\mid d\). Rounding downward at scale \(10^{28}\) gives a total interval of width at most the number of supported moduli in scaled units for every \(f\). The code sums \(\varphi(f)|A_f|\) by short intervals between rational endpoints within powers of two.

The middle and first-variable norms can now be bounded by the unsplit square roots \((H+B/f)^{1/2}\). In a middle-smoothed family or in the sharp variant, take the minimum of the ordinary norm charge and the explicit-formula charge with the appropriate strip correction. Each product in this integrated bound has \(F(pf)\ge F(f)/p\), since a spacing square root decreases by at most \(\sqrt p\) and every explicit-formula coefficient is nondecreasing in \(\log f\). Sums and minima preserve this inequality. Thus (17) applies to the full weighted remainder before any subdivision. The numerical intervals then use the lower end in the spacing denominators and the upper end for the logarithmic costs.

For the full-conductor norm, the Brun–Titchmarsh bound also applies to the larger companions of a prime \(p\) in its residue class, using modulus \(2f\) for odd primes. For a positive parameter \(c\) set \(T=2f e^c\) and \(\rho=\min(1,4f/(\varphi(f)c))\). The number of companions in \((p,p+t]\) is bounded by
\[
\frac{\rho t+(1-\rho)\min(t,T)}{2f}.
\]
Use integer spacing up to \(T\) and the progression bound after \(T\), where \(\log(t/(2f))\ge c\). Partial summation with weight \(1/\sqrt{p+t}\) now splits the companion bound into fractions \(\rho\) of the full spacing integral and \(1-\rho\) of its part up to \(T\). After summing over the smaller prime and both pair orientations, the resulting coefficient of \(1/f\) is at most \(\rho B_0+(1-\rho)TH\), where \(H\) bounds the reciprocal prime mass and \(B_0\) bounds \(2\sum_p(\sqrt{U/p}-1)\). Here \(\sqrt{1+T/p}-1\le T/(2p)\). Take the minimum with the constant spacing coefficients, including \(H(U-A)/2\) from the number of integers of one class in the entire window \([A,U]\). For fixed \(c\), the new coefficient can be written as \(B_0-(1-\rho)(B_0-TH)_+\) before taking those fixed minima. It is nondecreasing when a new prime factor is added to \(f\), so the new square root still satisfies the hypothesis for (17). In a numerical interval use the upper endpoint for \(T\) and the product of the smallest eligible factors for \(f/\varphi(f)\). [Montgomery and Vaughan, The large sieve, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

The long and middle variables, including ramps, are above \(z_s\). If the first variable equals a prime \(p\le z_s\), its true grouped coefficient at \(f\), for \(p\nmid f\), is \(A_f^E-A_{fp}^E\). This follows because every term whose modulus contains \(p\) vanishes in the original character sum on the first prime \(p\). When \(p\mid f\), the primitive character vanishes already. The principal term is still charged in §4, so the correction includes \(f>1\) only. Put \(u=fp\). Relative to the mass \(\varphi(u)|A_u^E|\), the correction carries \(1/((p-1)\sqrt p)\) and the middle norm is bounded by
\[
r_0+r_1\sqrt{p/u}.
\]
The long-prime bound uses \(\log u\) in place of \(\log f\). As a function of \(u\), each old prime-factor contribution persists under \(u\mapsto pu\) for a newly added prime and decreases by at most the square root of that new prime. Hence this correction also satisfies (17). In each conductor interval the sums of \(1/((p-1)\sqrt p)\) and \(1/(p-1)\) over relevant divisors are bounded using the smallest eligible primes whose product fits under the interval's upper endpoint. This gives an upper bound because both summands decrease with \(p\).

Since some of the factors removed by (17) are between \(z\) and \(z_s\), divide by their volume discount when normalizing by \(V_N(z)\). The reciprocal discount is the same bounded prime product as in §4. Choose the smaller of this entire directed estimate and the partial grouping estimate for each family and its fixed principal term. [Full conductor enumeration](conductor.py) · [Switched costs](spectral.py)

## 11. Mean squares over primitive characters

Let \(v,u\) be coprime squarefree odd integers. Use all characters on \(v\) and primitive characters on \(u\), with weight \(1/\varphi(vu)\) for each character. For two primes coprime to \(vu\) with difference \(n\), their normalized inner product over this family is
\[
 \mathbf 1_{v\mid n}\prod_{p\mid u}\left(\mathbf 1_{p\mid n}-\frac1{p-1}\right).
 \tag{19}
\]
For each prime factor of \(u\), ordinary orthogonality on the local group gives \(\mathbf 1_{p\mid n}\). The principal character on that group has weight \(1/(p-1)\) and is removed by the primitivity requirement. The diagonal density and the factor for the spacing term are
\[
 D(u)=\prod_{p\mid u}\frac{p-2}{p-1},\qquad
 C(u)=\frac1{\varphi(u)}\prod_{p\mid u}\left(2-\frac3p\right).
 \tag{20}
\]
Indeed, the absolute value of the product in (19), multiplied by \(\varphi(u)\), is \(\prod_{p\mid(u,n)}(p-2)\). Expanding each factor as \(1+(p-3)\) gives a sum over divisors \(d\mid(u,n)\) with nonnegative coefficients \(\prod_{p\mid d}(p-3)\). For any prime window with reciprocal mass bounded by \(H\) and off-diagonal spacing cost bounded by \(B/m\) at odd modulus \(m\), use that cost at \(m=vd\) in each divisor term. The squared norm is at most
\[
 H D(u)+\frac{B}{v\varphi(u)}\sum_{d\mid u}\frac{\prod_{p\mid d}(p-3)}d
 =H D(u)+\frac{B C(u)}v .
 \tag{21}
\]
Primes meeting \(vu\) vanish in the character sums. Discarding the overall principal character can only decrease the norm. The same bounds hold for prime weights bounded in absolute value by \(p^{-1/2}\), including the ramps.

For the grouping in (14), expand each short norm by \(\sqrt H\sqrt{D(u)}+\sqrt B\sqrt{C(u)/v}\). An explicit pointwise bound contributes an additional factor \(\sqrt{D(u)}\) when used as a mean-square bound. Thus every term after multiplying two norms uses the weight
\[
 v^{-\sigma}D(u)^{1-\sigma}C(u)^\sigma,
 \qquad \sigma\in\{0,1/4,1/2,3/4,1\}.
 \tag{22}
\]
In particular the geometric mean in §10 uses the quarter exponents in (22). A new prime \(p\) multiplies both \(D\) and \(C\) by a factor at least \(1/p\). The deletion inequality (17) therefore holds for the head weights and for their nonnegative rounded log moments. The positive outer-bin shifts keep their original weights \(v^{-\sigma}\). For the head, the denominator of \(D\) is \(\varphi(u)\) and that of \(C\) is \(u\varphi(u)\). Taking an integer square root or fourth root and testing its exact power rounds (22) upward on the arithmetic grid.

For full grouping put \(w_f=\varphi(f)|A_f|\). In a band \(\mathcal I\) with lower endpoint \(f_0\), sum \(w_f\), \(w_f D(f)\), and \(w_f C(f)\) with directed endpoints. Denote the sums by \(M,M_D,M_C\). The sum of the squared short norms weighted by \(w_f\) is at most
\[
 \min\left\{M(H+B/f_0),\ H M_D+B M_C\right\}.
 \tag{23}
\]
Here \(B\) may use the band bound from §10. The band upper endpoint bounds \(d\) and \(d/\varphi(d)\) for every \(d\mid f\) in (21), so that same Brun–Titchmarsh coefficient works on each divisor. For a range \([A,U]\) an additional cap for the squared all-character norm is \(H(1+\lfloor (U-A)/(2f_0)\rfloor)\). At an individual \(f\) this follows by bounding the number of odd primes in one residue class and applying Cauchy–Schwarz in that class. This cap satisfies the deletion condition since \(1+\lfloor x/p\rfloor\ge(1+\lfloor x\rfloor)/p\) for integer \(p\ge1\). When the first prime window lies within the enumerated range, the code directly sums its reciprocal mass and the companion integral from §5. The latter is \(2\sqrt U\sum_q q^{-1/2}-2\#\{q\}\). The enumeration includes the rounded lower integer endpoint and rounds the reciprocal square roots upward using scaled integer squares.

Cauchy–Schwarz in \(f\) bounds the sum of the product of two short norms by the product of the square roots in (23). The long-prime envelope uses the upper log endpoint of the band. For the sharp middle variant let \(J\) be the long-prime integral at that endpoint, and \(K\) its integral with a smooth middle-prime bound included. Then the middle factor in the band can also be bounded by
\[
 \sqrt{M_D}K+(e_0\sqrt{M_D}+e_1\sqrt{M_C})J.
 \tag{24}
\]
This follows from the triangle inequality for the middle norm and its two strips. For a smoothed middle variable the strip terms are zero. The factors before summation over \(f\) decrease by at most \(1/\sqrt p\) per norm when adding a new prime factor \(p\) to \(f\). The explicit-formula slopes are nonnegative and the spacing coefficient in §10 is nondecreasing under this change. These facts apply to the original bound and the primitive alternatives, so (17) applies to each before forming the band bounds. The short-prime deletion charge in §10 is included with its original upper bound. [Directed weights and recurrences](folded.py) · [Exact conductor sums](conductor.py) · [Independent rational checks](check_primitive.py)

## 12. Sharper zero counts for the prime windows

In (10) one may use any \(\alpha>1/2\) with \(\sigma=1/2+\alpha\le3\). The contribution from \(\Re L'/L(\sigma+iv)\) is at most \(-\zeta'(\sigma)/\zeta(\sigma)\). One upper bound is
\[
 -\frac{\zeta'}{\zeta}(\sigma)\le\frac1{\sigma-1}+\frac{\sigma-1}{e\sigma}.
\]
Use the quotient of the ordinary sums for \(-\zeta'\) and \(\zeta\). The unimodal function \(\log x\,x^{-\sigma}\) bounds the first sum by its integral on \([1,\infty)\) plus its maximum. The integral of \(x^{-\sigma}\) bounds the second sum below. A sharper estimate retains both sums through \(M=64\). With \(\delta=\sigma-1\), the numerator tail is at most \(M^{-\delta}(\log M/\delta+1/\delta^2)\), and the denominator tail is at least \((M+1)^{-\delta}/\delta\). These are the integrals of the corresponding decreasing summands, starting at \(M\) and \(M+1\), respectively. The code uses this last quotient with directed endpoints. Write \(D_\sigma\) for the chosen upper bound.

For \(\Re w>0\) the integral formula for the digamma function gives
\[
 \psi(w)=\log w-\frac{1}{2w}
  -\int_0^\infty e^{-wt}\left(\tfrac12\coth(t/2)-\tfrac1t\right)dt.
\]
The kernel in parentheses is between \(0\) and \(t/12\). To see the upper bound, multiply \(\coth x\le 1/x+x/3\) by \(x\sinh x\) and compare the coefficients of the hyperbolic series. The lower bound follows from \(x\cosh x\ge\sinh x\). Hence \(\Re\psi(w)\le\log|w|+1/(12(\Re w)^2)\). Here \(w=(\sigma+\kappa+iv)/2\) with \(\kappa\in\{0,1\}\). We have \(|w|\le(|v|+4)/2\) and \(\Re w\ge\sigma/2\). [NIST DLMF, (5.9.13)](https://dlmf.nist.gov/5.9#E13)

The completed logarithmic derivative and the cancellation of its real constant as in §5 yield
\[
 \sum_\gamma \frac{\alpha}{\alpha^2+(v-\gamma)^2}
 \le \tfrac12\{\log(f(|v|+4))+G_\alpha\},\qquad
 G_\alpha=\max\left(0,2D_\sigma+\frac{1}{3\sigma^2}-\log(6.28)\right).
 \tag{25}
\]
The last term uses \(2\pi>6.28\). The count in a bin of radius \(r\) is bounded by \((\alpha^2+r^2)/(2\alpha)\) times the braces in (25). Repeat the summation from (11), with separate bin widths for the choices of \(\alpha\). Each option yields an upper envelope with nonnegative coefficients for \(1,\log f,\log(|\tau|+4)\). A candidate with larger coefficients in all three positions can be dropped. The directed series quotient gives \(G_{0.7}\le7.321177325\), \(G_1\le1.325453322\), and \(G_{1.35}=0\). [Window envelopes](spectral.py) · [Directed constants](zero-count-series-audit.log)

The long-prime ramp width can be set independently of the middle strip width. Use the chosen long width in the prime-sum explicit formula, in the two strip masses in the principal term, and in the lowest possible long prime in the middle-strip principal estimate. Both widened windows must lie above the conversion cutoff.

### The two ramps and the interior interval

Write the plateau as \([A,U]\) and its outer endpoints as \(A_0=A-\eta\), \(U_0=U+\eta\). The derivative of \(\phi=G/u\) on the three open pieces is respectively \(A_0/(\eta u^2)\), \(-1/u^2\), and \(-U_0/(\eta u^2)\). Their absolute integrals are \(1/A\), \(1/A-1/U\), and \(1/U\). After integration by parts, each derivative integral with phase \(e^{itu}\) also has magnitude at most \(2/|t|\) times the largest absolute value of that derivative on its piece. The endpoint terms and the integral of the absolute derivative of the monotone integrand sum to twice that largest value. Hence another bound for the Fourier transform is
\[
 \frac1{|t|}\left[
 \min\!\left(\frac1A,\frac{2}{\eta A_0|t|}\right)
 +\min\!\left(\frac1A-\frac1U,\frac{2}{A^2|t|}\right)
 +\min\!\left(\frac1U,\frac{2U_0}{\eta U^2|t|}\right)\right].
 \tag{26}
\]
The outer integration by parts across the full support produces no endpoint term, since \(\phi\) vanishes at \(A_0,U_0\). The code takes the minimum of (26) and (9) at the left edge of each zero bin.

For a proper prime power \(p^k\) with \(k\ge3\), its contribution to the explicit formula before removal is at most \(p^{-k/2}/k\). For \(3\le k\le24\) put \(X_k=\max(2,e^{A_0/k})\). Bounding the prime sum by all integers and applying the decreasing-function integral gives
\[
 \frac1k\left(X_k^{-k/2}+\frac{X_k^{1-k/2}}{k/2-1}\right).
\]
For \(k\ge25\) use \(X_k=2\), replace \(1/k\) and \((k/2-1)^{-1}\) by their values at 25, and sum the geometric series with ratio \(2^{-1/2}\). The square contribution and the other terms of the prime envelope retain their bounds from §5.

### Integrated counts for wider zero intervals

Consider a zero bin \([x,x+w]\) relative to the Mellin frequency. Integrate the left side of (25), in that coordinate, over \([x-e,x+w+e]\) for \(e>0\). Each zero in the bin contributes at least \(\arctan(e/\alpha)+\arctan((w+e)/\alpha)\). Indeed, the contribution is the sum of two arctangents whose arguments are nonnegative and have a fixed sum. Concavity of \(\arctan\) on the nonnegative reals gives the minimum at a bin endpoint. Since \(\arctan t\ge\pi/2-1/t\) for \(t>0\), the normalized count coefficient may be taken to be
\[
 \frac{w+2e}{2(3.14-\alpha/e-\alpha/(w+e))},\qquad e\ge 2\alpha.
 \tag{27}
\]
Here the coefficient multiplies \(\log f+\log(4+|\tau|)+G_\alpha+\log(1+(x+w+e)/4)\). This uses \(4+|\tau+v|\le (4+|\tau|)(1+|v|/4)\). The local bound in §5 remains available with the bin midpoint in the logarithm and coefficient \((\alpha^2+w^2/4)/(2\alpha)\). The program tries \(e=2\alpha,3\alpha,4\alpha,5\alpha\), and takes the smallest count coefficient with its own logarithmic offset. Wider bins start outside the central interval, use widths \(\max(w_0,x/5)\), and stop beyond \(4096\). Thereafter the fixed-width local count and the \(t^{-2}\) part of (9) give the same integral tail bound as in §5, starting one fixed width before the last cutoff. All constants used in these count bounds are rational. [Zero envelopes and prime powers](spectral.py)

One can also use (27) for centred intervals. Write \(Z(t)\) for the number of zeros with \(|\gamma-\tau|\le t\), including multiplicities. Take \(t_0=0<t_1<\cdots<t_m\) and let \(M_i\) be the rounded upper Fourier envelope at \(t_i\) for \(0\le i<m\). Each constituent of the envelope is decreasing, so the rounded heights are nonincreasing. Set \(M_m=0\). The contribution on \(|\gamma-\tau|\le t_m\) is at most
\[
 \sum_{i=0}^{m-1}(M_i-M_{i+1})Z(t_{i+1}).
\]
The positive steps on the right telescope to a majorant of height \(M_i\) wherever \(t_i\le|\gamma-\tau|<t_{i+1}\). The closing endpoints can only add weight. Bound each \(Z(t_{i+1})\) by (27) with \(w=2t_{i+1}\) and logarithmic offset \(t_{i+1}+e\), or by the local centred count. This uses the full interval once at each step height. The cutoff grid starts at the chosen central radius and takes further steps of size \(\max(w_0/8,t/10)\), ending beyond \(4096\). The remaining tail uses the same fixed-width bound. [Directed comparison of the Fourier envelopes](cumulative-zero-envelope-audit.log)

For a family with sharp middle variable, if the long plateau ends at \(U=\log B-q_0-r_0\), where \(q_0,r_0\) are the lower logs of the first and middle primes, then every product beyond the plateau has zero Mellin weight. The upper log ramp can therefore be extended with the same underlying weighted sequence and the same bound for the principal contribution. In the Fourier estimates use the lower width at \(A_0,A\) and the upper width at \(U,U_0\). The estimate that uses a smoothed middle variable keeps the original long ramp. This ensures that it has the strip charge from §10.

## 13. Direct logarithmic weights for the ordinary sieve

The ordinary sieve can test the Richert weight with \(\lambda=3-b/\log y>0\). Use \(\lambda^{-1}(1-\log q/\log y)\) on the subtraction for each \(z<q\le y\). If the complement \(m<N\) survives the lower sift and the square corrections, all primes in the weighted range occur once. For \(\Omega(m)\ge3\) their total logarithmic weight is at least \(3-\log(m)/\log y\ge\lambda\), since prime factors beyond \(y\) have nonpositive logarithmic weight. The score is then nonpositive. The existing square and endpoint costs cover the other exceptions. In bin \(j\), the subtraction for this test is bounded using the factor \((Y-j+1)/(Y\lambda)\). A strictly positive ordinary remainder with these weights suffices for \(P_2\). [Directed ordinary bounds](ordinary.py) · [Richert, Selberg's sieve with weights](https://doi.org/10.1112/S0025579300004563)

## 14. Large-sieve means on the enumerated conductors

The support of the upper Rosser weight is closed under taking divisors. At each checked position, the cost there and the earlier costs in a subsequence are no larger than the costs at the same positions of the original sequence. Fix a conductor \(f\) and a retained prime set \(E\). If \(f\) is supported, its admissible extensions by primes of \(E\) are also closed under taking subsets. Let \(t_j\) be the sum of \(g(p_1)\cdots g(p_j)\) over the admissible extensions of size \(j\), so \(t_0=1\) and \(\varphi(f)A_f^E=\mu(f)\sum_j(-1)^jt_j\). For \(H=\sum_{p\le z_s,\ p\text{ odd}}g(p)\), one has \((j+1)t_{j+1}\le Ht_j\). Each larger extension occurs \(j+1\) times in this comparison by deleting one of its factors. For \(H\le2\) the sum lies in \([1-t_1,1]\), proving \(\varphi(f)|A_f^E|\le1\). For \(2\le H\le3\) the bounds \(1-t_1\) and \(1-t_1+t_2\) give an absolute bound of \(1-H+H^2/2\). For larger \(H\) the absolute sum is at most \(e^H\). A conductor outside the support has zero weight.

Let \(W_E\) be the product of \(1-g(p)\) on the deleted primes, as in (17). Expanding the deletion of each prime and using \(W_E\le\prod_{p\mid d}(1-g(p))\) for each deleted divisor \(d\) yields the pointwise bound
\[
 W_E\varphi(f)|A_f^E|\le\varphi(f)\sum_{g:f\mid g}|A_g|\prod_{p\mid g/f}(1-g(p)).
 \tag{28}
\]
Only the enumerated all-prime support enters the sum on the right. The program applies (28) by transferring the directed absolute coefficient of each enumerated \(g\) to its divisors, with the displayed positive discounts. It then takes the minimum with the absolute bound from the preceding paragraph for each \(f\). Within each conductor band it bounds the sums of the resulting weights, those weights multiplied by \(D(f)\) or \(C(f)\), and the maximum of the weight divided by \(f\). The rational check repeats this computation using exact coefficients for 64 deletion patterns. [Conductor enumeration](conductor.py) · [Independent rational checks](check_primitive.py)

For primitive characters of conductor \(f\), their Gauss sums have absolute value \(\sqrt f\). Expanding in additive characters and applying Bessel's inequality bounds \((f/\varphi(f))\sum_{\chi\bmod f}^{*}|P_\chi|^2\) by the sum of the squared additive sums at the reduced fractions \(a/f\). Within a conductor band with upper endpoint \(F\), any subcollection whose members share a divisor \(g\) has circular separation at least \(g/F^2\) between distinct reduced fractions. Indeed, after subtracting any integer the numerator of a nonzero difference is a nonzero multiple of the common divisor. For prime variables in \([A,U]\), write each odd prime as \(2n+1\) and use the fractions \(2a/f\). These run over the same reduced fractions because \(f\) is odd. The integer interval for \(n\) has at most \((U-A)/2+1\) elements. The additive large sieve then bounds the weighted mean square of a prime sum by
\[
 H_P\left((U-A)/2+1+F^2/g\right)
 \max_f\frac{W_E\varphi(f)|A_f^E|}{f},
 \tag{29}
\]
where \(H_P\) is an upper bound for its reciprocal prime mass. The Mellin phase and the ramp can be included in the coefficients. The program tests the entire band with \(g=1\) and the partition by \(\gcd(f,1155)\). [Montgomery and Vaughan, The large sieve, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

In each group take the smaller of (29) and the character mean-square bounds using its transferred moments. Cauchy–Schwarz charges the product of the first and middle norms times the long-prime explicit formula. It can also use the first and long norms times the smoothed middle-prime formula, including the sharp middle strips where used. The third option combines the first norm, the square root of the primitive diagonal mass, and both explicit formulas. The short-prime correction of §10 is charged separately. The original all-prime bound from (17) and the transferred bound are compared after summation over their respective bands. [Combined remainder](spectral.py)

## 15. Complementary ramps at the short cutoff

Write \(Y=\log y\) and \(B=e^b\) for the quadratic weight or \(B=e^{b+\delta}\) for the log-averaged weight. For a one-medium bin with lower log endpoint \(u\), take \(T=(\log B-u)/2\) and \(U=\log B-u-Y\). For a zero-medium triple use \(u=Y\). Each of these families has \(Y<T<U\). Choose a positive log width \(\eta\le(T-Y)/2\). Define \(h_T(x)=1\) for \(x\le T\), let it decrease linearly to zero at \(T+\eta\), and put it equal to zero beyond that point.

Among the two large factors of a one-medium triple, at most one has logarithm greater than \(T\) on the product support. The same holds among all three factors in the zero-medium case. If \(h_i=h_T(\log p_i)\) for these two or three factors, then on that support
\[
 \prod_i h_i +\sum_j (1-h_j)\prod_{i\ne j}h_i=1.
\]
For the family with all factors short, use \(h_T\) on each of them. For the family with a designated long factor, use \(1-h_T\) on that factor and \(h_T\) on the other large factors. Symmetry over the ordered factors gives the same coefficients as in §4. For each set of distinct factors the total weighted multiplicity is exact. The same identity bounds the weighted repetitions by the repeated-factor charge in §4 or §9.

Keep the middle lower endpoint at \(Y\), with the complementary upper ramp from \(T\) to \(T+\eta\). In the all-short family the last factor has the usual lower ramp into \(Y\) and the same upper ramp. In the designated-long family its lower ramp runs from \(T\) to \(T+\eta\), and its upper plateau endpoint is \(U\). If the middle lower endpoint is sharp, the upper ramp past \(U\) has zero product weight. In the zero-medium family the first factor also carries \(h_T\). Its mean square can use the full support \([Y,T+\eta]\) and the coefficient cap \(p^{-1/2}\).

The identity accounts for both transition regions in the principal main term. For the sharp middle version only the all-short last-variable strip below \(Y\) requires a new charge. Smoothing the middle variable adds its lower strip below \(Y\). In this latter charge use the actual lower support of the last variable and its prime moment, as in §6. In the sharp middle mean-square comparison of §10, its difference from the corresponding smoothed middle window is confined to the lower strip. The Fourier estimates use the lower and upper widths of their respective plateaux. The switch cutoff is below \(Y\) by more than the width of each lower strip there, so the only possible local correction is still at the first factor.

The program uses the lesser of the requested width and \((T-Y)/2\) in each family. The rational check evaluates both families over ordered factors at rational log coordinates, including repeated factors, points at the partition cutoffs, and products at the end of the support. [Window construction](spectral.py) · [Exact check](check_primitive.py)

### Fourier mass and weighted companion sums

For a plateau on \([A,U]\) with outer endpoints \(A_0,U_0\), the integral of \(G(u)/u\) is
\[
 \log(U/A)+\frac{U_0}{U_0-U}\log(U_0/U)
          -\frac{A_0}{A-A_0}\log(A/A_0).
\]
This follows by integrating the two linear ramps and the constant plateau. Use this integral for the uniform Fourier bound and for the trivial zeros in (8). In the count (25), the additive constant \(c_\alpha=2D_\sigma+1/(3\sigma^2)-\log(6.28)\) may be negative. The combined factor \(\log f+\log(4+|\tau|)+c_\alpha\) is positive for every nonprincipal conductor, since \(f\ge3\) and \(c_\alpha\ge-\log(6.28)\). The upper bounds for the masses of the zero intervals can therefore multiply this combined factor. After the other positive costs are added, increasing the resulting constant coefficient to zero when negative gives a linear upper envelope with nonnegative coefficients for the moment sum.

For the middle prime, use \(h_T(\log p)/\sqrt p\) as the coefficient bound, extending it to the lower strip when present. Its square contributes to the diagonal, using the square of the left-endpoint height on each ramp bin. For off-diagonal pairs, let \(d\) be the odd modulus and fix the smaller prime \(p\). The weighted companion sum is at most
\[
 \sum_{p'>p,\ p'\equiv p\bmod d}\frac{h_T(\log p')}{\sqrt{p'}}
 \le \frac1{2d}\int_p^{e^{T+\eta}}\frac{h_T(\log t)}{\sqrt{t}}\,dt.
\]
The integrand decreases throughout that interval, and the odd companions are spaced by \(2d\). Including both orders gives the off-diagonal coefficient of \(1/d\) by summing \(h_T(\log p)/\sqrt p\) times the integral on the right. For \(p\le e^T\), this integral is \(2(\sqrt{E}-\sqrt p)\) with
\[
 \sqrt{E}=e^{T/2}\frac{e^{\eta/2}-1}{\eta/2}.
\]
Thus the same spacing bound as in §5 applies with upper endpoint \(E\), summing only over primes in the plateau. For a ramp bin \([u,v]\), bound the companion integral by \(2(2e^{(T+\eta)/2}-(T+\eta-u+2)e^{u/2})/\eta\), its value at \(p=e^u\). The coefficient from this bin is at most this value times \(H(u,v)h_T(u)e^{v/2}\). The code uses eight equal ramp bins and also takes the unweighted bounds. These estimates apply to each divisor term in the primitive expansion. They also apply to the tapered first factor in the zero-medium families. [Directed weighted norms](spectral.py) · [Direct prime checks](check_primitive.py)

## 16. Separate switched sieve levels by first factor

For each one-medium bin, put its two complementary families in a single group. Put the zero-medium families in their own group whenever they occur. Round the interior first-prime breaks down to the fine log grid of the principal-term calculation, and merge coincident breaks. The consecutive groups then cover the underlying triples according to the bin of their medium factor. All prime and character windows for that group use the rounded breaks.

The principal contribution of a one-medium group uses only the fine bins of its first factor in the sums in §4 and §9. The final one-medium group can include the entire remaining range of fine bins through \(Y\). This gives an upper bound when the group ends earlier at \(\log B-2Y\). The zero-medium group uses the zero-medium principal contribution. Each group charges its own ramp terms and a full repeated-factor bound. It also pays the prime endpoint charge at its own upper sieve cutoff.

Choose an admissible capacity \(k_i\) and its cutoff for each group \(i\). For each such choice, the upper sieve majorizes the contribution of that group by its principal bound plus its Mellin remainder and endpoint charge. These arguments take place on the separate nonnegative sequences. Their upper bounds add over the groups, so choosing the least total charge for each group among the tested capacities is valid on the entire closed cell. The verifier subtracts the resulting sum from the single ordinary budget. Its log prints the selected nominal levels in order of the first-factor bins and then for the zero-medium group if present. [Verifier](spectral.py) · [Fine-bin partition check](check_primitive.py)

## 17. Ordinary upper bounds from exact finite supports

### Selecting the stopping prefixes

Visit the primes through \(z\) in decreasing order as in §2. In the upper sieve, allow a prefix to be discarded only at odd depth. At an accepted odd prefix, accept all children at the next depth and resume the tests at their children. On a particular integer, the sum of complete inclusion–exclusion over the descendants of a first rejected prefix is either \(-1\) or \(0\). The resulting polynomial therefore majorizes the unsifted indicator. For a level \(D\), an odd prefix of product \(d\) can be retained only if both it and its largest immediate child have product at most \(D\). This enforces the level on every eventual term.

For a rejected prefix \(d\), let \(p\) be the last prime and take the expectation in the independent model with probabilities \(g_N\). Its contribution to the normalized gap of the upper sieve is
\[
 \frac{g_N(d)}{\prod_{p\le\ell\le z}(1-g_N(\ell))}.
\]
Indeed, the other condition for a nonzero rejected contribution is the absence of every smaller prime. The expression increases with each probability, so the all-prime calculation bounds the gap for every deletion pattern. Sum this expression only over the first rejected prefixes.

For an ordinary prime bin the program selects a stopping rule by comparing two positive costs at each odd prefix. The first is its proposed contribution to the principal gap. The second is the fee for retaining that term and the sum of the costs of the mandatory even children. Each even child has an ordinary term fee and independent decisions at its odd children. The program computes this recursion at several multiples of the estimated progression cost. For a selected rule, enumerate the supported divisors and add their signed contributions at every inducing conductor before taking absolute values. Apply (17) to these coefficients and charge the actual grouped progression bound. The output uses its directed principal gap and progression cost. The proof allows any of the selected stopping rules, independently of the objective used to choose it. [Stopping rule and regrouping](ordinary_inclusion.py)

The short-prime deletion in §3 applies with the full set of primes in this finite support. If this set has more than 16 primes, add \(b\max(0,|P_0|-16)\max w\) to the secondary error before division by \(\sqrt N\), where \(w\) is the ordinary weight. This is an upper bound for the extra deleted chains in (15) or §9. The direct charge for removing chains from the original sifted sequence uses the full \(|P_0|\). The log modulus includes the fixed prime power in the ordinary bin and is at most the same ordinary level as in §3. [Ordinary charge](ordinary.py) · [Exact subset checks](check_primitive.py)

### Signed conductor coefficients of a fixed Selberg square

For the finite set of squarefree \(d\le R\) supported on odd primes through \(z\), choose nonnegative dual weights \(a_d\) with sum 1 as in the appendix. Write \(X_p\) for the Bernoulli variable of mean \(g(p)=1/(p-1)\), and put \(Y_p=1-X_p/g(p)\). The linear Selberg factor in these variables is \(F=\sum_d a_d\prod_{p\mid d}Y_p\). It is 1 when every \(X_p=0\), so its square is a pointwise upper bound. For an inducing conductor \(f\), the signed coefficient is
\[
 A_f=\mathbb E\!\left[F^2\prod_{p\mid f}\frac{X_p-g(p)}{1-g(p)}\right].
\]
For a monomial coming from the expanded square, the inserted factors retain precisely the terms whose modulus contains \(f\). They multiply such a term's expectation by 1.

One can also expand this expectation in the dual weights. On a pair \(d,e\), write \(c=(d,e)\) and \(b_0=de/c^2\). The coefficient vanishes unless \(f=b_0u\) with \(u\mid c\). For such a pair and conductor its multiplier on \(a_da_e\) is
\[
 \mu(b_0)\prod_{p\mid c/u}(p-2)\prod_{p\mid u}(p-3).
\]
This uses \(\mathbb E[Y_p]=0\), \(\mathbb E[Y_p^2]=p-2\), and \((X_p-g(p))/(1-g(p))=-Y_p/(p-2)\). Summing each conductor with its sign gives the absolute moments for (17). The all-prime principal term is \(A_1\). Conditioning on the absence of the deleted primes increases the expectation of the nonnegative square by at most the reciprocal probability of their absence. This cancels with the volume factor in the ordinary normalization, since the square's prime set is contained in the original sift. Direct rational expansion of the squares verifies the grouped coefficients and the conditioning inequality. On the recorded comparisons the alternative remained above the selected Rosser upper costs. [Conductor calculation](ordinary_selberg.py) · [First-cell comparison](ordinary-signed-square-first.log)

## 18. Primitive character counts for the ordinary quadratic remainder

Let \(D_\chi\) be the conductor of an individual primitive character, \(\kappa\in\{0,1\}\) its parity, and \(\delta_\chi\) the indicator of the primitive principal character. Put \(\alpha=1.93\) and \(\sigma=1/2+\alpha=2.43\). The denominator comparison used in §9 and the real Hadamard formula give
\[
 B_\chi^{\rm quad}\le\frac1\alpha\left(
    \frac12\log\frac{D_\chi}{\pi}
    +\frac12\psi\bigl((\sigma+\kappa)/2\bigr)
    +\Re\frac{L'}{L}(\sigma,\chi)
    +\delta_\chi\left(\frac1\sigma+\frac1{\sigma-1}\right)
 \right).
\]
In the real part of the Hadamard formula the constant cancels by taking the completed logarithmic derivative on the critical line away from zeros, where the functional equation gives real part zero. The bound holds for the trivial primitive character using the pole terms shown.

Use \(\psi(x)\le\log x-1/(2x)\), and use the upper endpoint \(\kappa=1\) for both parities. The Euler product gives
\[
 \Re\frac{L'}{L}(\sigma,\chi)
 \le -\frac{\zeta'}{\zeta}(\sigma)
 = \sum_p\frac{\log p}{p^\sigma-1}.
\]
Sum the primes through 128 using directed logarithms. The remainder is at most
\[
 \frac{128^{1-\sigma}}{1-128^{-\sigma}}
 \left(\frac{\log 128}{\sigma-1}+\frac1{(\sigma-1)^2}\right),
\]
by replacing the primes beyond 128 with integers and using a decreasing integral. Combining these terms with the archimedean factor gives the upper constant \(-1/16\) after division by \(\alpha\). The pole coefficient after division by \(\alpha\) is less than \(3/5\). Thus
\[
 B_\chi^{\rm quad}
 \le \frac{50}{193}\log D_\chi-\frac1{16}+\frac35\delta_\chi .
\tag{30}
\]
In particular, when \(D_\chi\le M\) and \(\log M\le3L/5\), the bound is at most \((30/193)L+3/5\). Inserting this in the secondary term calculation of §9 bounds everything beyond the nontrivial zeros by \(3L^2+30L+50\) for **each** character with at most 16 pruning primes. Indeed, the chain charges contribute at most \(L((8/5)L/\log2+16)/4\); the remaining pole and trivial-zero costs are bounded by the expression in §9 with \(B_\chi^{\rm quad}\le(30/193)L+3/5\). For a larger block use the additional chain estimate of §17. [Directed constant](smoothing.py) · [Hadamard formula inputs](https://arxiv.org/abs/1709.07609v3)

In an ordinary upper sum for \(q^j\), group the characters on the small-prime block as in (14). For a prefix \(v\) and a block conductor \(u\), take \(M=q^jvu\). There are \(\varphi(q^jv)\varphi^*(u)\) characters in this family, where \(\varphi^*(u)=\prod_{p\mid u}(p-2)\). Their conductor is at most \(M\). Only the family \(u=1\) has a principal character, and it has at most one. After division by \(\varphi(q^jv)\), the pole fee relative to the primitive count is at most \(3/(5\varphi(q^j))\), uniformly in \(v,u\). Thus the fee is bounded by the same block coefficient \(|A_{v,u}|\) times \(\varphi^*(u)\) times the directed bound
\[
 \sqrt N\left(\frac{50}{193}\log(q^jvu)-\frac1{16}
    +\frac3{5\varphi(q^j)}+(3b^2+30b+50)e^{-a/2}\right).
\]
The resulting positive bound is nondecreasing in the log modulus. The proof of (17) still applies with \(\varphi^*(u)\) in place of \(\varphi(u)\), since adjoining an odd prime multiplies \(\varphi^*\) by \(p-2\ge1\). The first log moment is handled separately in the same way. Outside the folded block the old positive bin recurrences count the additional prime factors of \(v\). For a chosen finite stopping rule, the computation instead groups its exact support on the full sift as in §17, weighting each \(|A_f|\) by \(\varphi^*(f)\). The verifier takes the minimum of these bounds and the former all-character bounds. The ordinary upper main terms are calculated from the corresponding sieve rules. [Ordinary primitive moments](ordinary.py) · [Exact conductor tests](check_primitive.py)

## Appendix. Finite Selberg check on the first cell

On the first cell one can replace the converted Rosser upper weight by a Selberg square of level \(R^2\). Take \(R\ge z\), with \(R<y e^{-\eta}\), and use odd squarefree \(d\le R\) coprime to \(N\). Put \(g(p)=1/(p-1)\), \(h(p)=1/(p-2)\), \(G_N(R)=\sum_{d\le R}h(d)\) on this support, and restrict \(G_{N,d}\) further by coprimality to \(d\). The choice
\[
\lambda_d=\mu(d)\frac{h(d)}{g(d)}\frac{G_{N,d}(R/d)}{G_N(R)}
\]
has \(\lambda_1=1\). The principal square is \(1/G_N(R)\). To see this, write \(g([d,e])=g(d)g(e)/g((d,e))\) and expand \(1/g((d,e))=\sum_{\ell\mid(d,e)}1/h(\ell)\). The inner quantities after regrouping are \(\sum_{\ell\mid d}\lambda_d g(d)=\mu(\ell)h(\ell)/G_N(R)\).

If a product prime \(q\le R\) is removed from the local measure, the square's expected value increases by at most \(1/(1-g(q))\). This follows by conditioning on the absence of \(q\) in the independent small-prime measure and using the nonnegativity of the square. Such an exception is unique. With \(C_N(R)=\prod_{p\le R,\ p\mid N,\ p>2}(1+h(p))\), dividing the all-prime sum by the omitted-prime Euler factors gives \(G_N(R)\ge G_{\rm all}(R)/C_N(R)\). The part of \(C_N(R)\) through \(z\) cancels with \(V_N(z)\) in the principal term.

For the progression error the check uses \(|\lambda_d|\le C_N(R)\Lambda_d\), where
\(\Lambda_d=\min\{1,(h(d)/g(d))G_{\rm all}(R/d)/G_{\rm all}(R)\}\).
The bound by 1 follows by inserting every divisor of \(d\) into the coprime sum \(G_{N,d}(R/d)\). For absolute pairs, write
\[
\sum_{d,e}\frac{\Lambda_d\Lambda_e}{[d,e]^\sigma}
=\sum_u \left(\prod_{p\mid u}(p^\sigma-1)\right)
 \left(\sum_{u\mid d}\frac{\Lambda_d}{d^\sigma}\right)^2.
\]
The identity is the expansion of \((d,e)^\sigma\) over the divisors of the squarefree gcd. Drop \(d=e=1\), and use \(2\log R\) for the log moment. One copy of the omitted factors through \(z\) cancels on normalizing the absolute-pair remainder. The remaining factors are bounded by prime products as in §4. This gives a finite comparison with the signed Rosser ledger at the first cell. [Verifier](selberg_low.py) · [Values](selberg-low.log)

For an ordinary upper sum one can instead take \(R\le z\) and a single fixed all-prime Selberg square. A nonnegative dual weight \(a_\ell=h(\ell)(1-\beta\ell/R)/Z\) for \(0\le\beta\le1\), normalized by \(\sum_\ell a_\ell=1\), gives \(\lambda_1=1\) by the same inversion as above. Its expectation is \(\sum_\ell a_\ell^2/h(\ell)\), and its coefficient mass satisfies
\[
\sum_d|\lambda_d|=\sum_\ell a_\ell\prod_{p\mid\ell}(1+1/g(p))=\sum_\ell \ell a_\ell .
\]
Conditioning on the primes dividing \(N\) being absent increases the principal expectation by at most the reciprocal probability of that event. With \(R\le z\) the factor cancels upon dividing by \(V_N(z)\). The absolute-pair progression cost uses the square of the coefficient mass and (1) up to \(q^jR^2\). The implementation computes both quantities from the first three moments of \(\ell^j h(\ell)\) and selects the smallest ordinary charge. [Implementation](ordinary_selberg.py) · [Comparison](ordinary-selberg-scan.log)
