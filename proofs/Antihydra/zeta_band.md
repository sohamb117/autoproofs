# A fixed-phase Riemann zeta test for the first failure of Antihydra

Research draft. The reduction is unconditional. The outstanding estimate concerns cancellation between values of **one** zeta function at the same fixed phase at all scales. The approach is inspired by the [Trollope–Delange formula for integer-base digits](https://www.kurims.kyoto-u.ac.jp/~kenkyubu/bessatsu/open/B34/pdf/B34_011.pdf#page=21). Here the dilation is rational and the statistic is a one-sided difference. I have not checked priority.

## The proposed estimate

Write $\beta=3/2$, $a=1/\beta$, $b=\ln\beta$, $e(t)=\exp(2\pi i t)$. Use $d_0=7$, $2d_{i+1}=3d_i+w_i$, $w_i=d_i\bmod2$ and put
$$
 K=\lim a^i d_i=7.8641772620566\ldots,\qquad u_*=\log_\beta K.
$$
The decimal is for orientation only. Alternatively $K$ is the unique number in $[7,8)$ for which $\{K\beta^i/2\}\in[0,1/3)\cup[2/3,1)$ at every $i\ge0$. Indeed if $K\beta^i=d+f$ with $0\le f<1$, these sectors require $f<2/3$ for even $d$, $f\ge1/3$ for odd $d$. The next integer part is forced to be $\lceil3d/2\rceil$, determining $K$ by shrinking intervals. Existence follows from the series below.

For $k\ne0$, $z_k=2\pi i k/b$, put
$$
 C_k=\frac{2(2^{1-z_k}-1)\zeta(z_k)}{b z_k},\qquad
 \delta_n=a^n/8,\qquad
 U_n^\pm(k)=e(\pm k\delta_n/2)\frac{\sin(\pi k\delta_n)}{\pi k\delta_n}.
$$
For a possible failure time $N>10^6$ and $N/2\le j<N$ define
$$
 H=\lceil\beta^N(N+1)^4\rceil,\quad L=\lfloor\beta^j/(j+1)^3\rfloor,\quad
 f_M(k)=(1-|k|/M)_+,\quad v_L=2f_{2L}-f_L.
$$
The real sum to bound is
$$
 Z(j,N)=2\Re\sum_{L<k<H}
 C_k e(k u_*) f_H(k)(1-v_L(k))\,[U_N^+(k)-U_j^-(k)].
$$

**Claim.** If the first failure is at $N$, then for **every** such $j$,
$$
 Z(j,N)>(N-j)/3-14. \tag{1}
$$
Thus for each $N\equiv1\pmod3$ above the [finite check](check.py) it suffices to find just one $j$ violating (1). Even the stronger single choice $j=\lceil N/2\rceil$ would allow a linear error of roughly $N/6$. The sum can be exponentially long. Its purpose is to isolate the needed cancellation.

## 1. Recovering the signs by a one-sided slope

Let $P(t)=\operatorname{dist}(t,2\mathbb Z)$ and define
$$
 R(x)=\sum_{r\in\mathbb Z} a^r[P(\beta^r x)-\beta^r x\mathbf1_{r<0}],\quad
 F(u)=R(\beta^u)/\beta^u+u .
$$
The negative tail is eventually zero locally. The positive tail converges uniformly. Since $R(\beta x)=\beta(R(x)-x)$, $F$ is continuous and 1-periodic. Define $\Phi=F+F'/b$ distributionally. Locally it equals $R'(\beta^u)+u+1/b$, with derivatives in their own arguments. Its interval averages are well defined by endpoint differences of $F$.

By telescoping, $K\beta^i=d_i+q_i$, $q_i=\sum_{r\ge0}a^r w_{i+r}/3$. Both digits recur since a constant tail would force $d_i$ or $d_i+1$ divisible by all powers of 2. Hence $0<q_i<1$, and $q_i<2/3$ for $w_i=0$, $q_i>1/3$ for $w_i=1$. The slope of the $i$th term of $R$ at $K$ is $1-2w_i$.

Let $A_n^+$ denote averaging over $[u_*,u_*+\delta_n]$ and $A_n^-$ averaging over $[u_*-\delta_n,u_*]$. For $n\ge10$ the displacement in $x=\beta^u$ is at most $8(\exp(b\delta_n)-1)<a^n/2$. For $0\le i<n$ the displacement in the argument of $P$ is then less than $1/3$. Going forward, an even cell cannot reach the next odd integer, while any crossing from an odd cell increases the slope. Going backward, an odd cell cannot reach the preceding odd integer, while any crossing from an even cell decreases the slope. These inequalities apply almost everywhere. For $r<0$ the total corrected slope is $-8$ throughout either interval. Indeed $7.7<K<8$ by the first three digits, and the only odd integer parts among $a^s x$, $s\ge1$, occur for $s=1,2,4,5$ there.

The tail from $r=n$ onward contributes less than 6 in absolute value to either average. Take the first four terms at cost at most 4. The remaining function $G$ satisfies $0\le G\le3a^{n+4}$. On an interval of $x$ from $x_1$ to $x_2$, integration by parts gives
$$
 \left|\int_{x_1}^{x_2}G'(x)\frac{dx}x\right|
 =\left|G(x_2)/x_2-G(x_1)/x_1+\int_{x_1}^{x_2}G(x)\frac{dx}{x^2}\right|
 \le 3a^{n+4}/x_1 .
$$
Divide by $b\delta_n$ and use $x_1>7$. The same argument follows by uniform convergence from finite truncations.

Write $S_n=n-2\sum_{i<n}w_i$. Consequently
$$
 (A_N^+-A_j^-)\Phi>S_N-S_j-12,
$$
since the mean of $u$ increases. At a first failure $S_N=(N+2)/3$ and $S_j\le j/3$ by the [balance rule](https://wiki.bbchallenge.org/wiki/Antihydra).

## 2. Fourier coefficients

For $0<\Re s<1$, integration by parts gives
$$
 \int_0^\infty P(x)x^{-s-1}\,dx=\frac{2(2^{2-s}-1)\zeta(s-1)}{s(s-1)}.
$$
For a justification, split at 1. The part below 1 is $1/(1-s)$. Continue this term and the convergent upper integral to $\Re s>2$, where two integrations by parts on the upper interval give the alternating series from the slope jumps $2(-1)^m$ at integers $m\ge1$, including the endpoint after cancellation. Continue back. Subtracting $x\mathbf1_{x<1}$ from $P(x)$ adds $1/(s-1)$ to the transform and gives absolute convergence on $\Re s=1$. Periodizing in $u$ gives the coefficient of $F$ at $k\ne0$ by dividing this corrected transform at $s=1+z_k$ by $b$ and adding the coefficient $-1/(b z_k)$ of $u$ on $[0,1)$. Thus $\widehat F(k)=C_k/(1+z_k)$, and $\widehat\Phi(k)=C_k$. At zero the finite part gives $\widehat F(0)=1/2+(1+\ln(2/\pi))/b$.

## 3. Cutting out the frequency band

Write $K_M$ for the Fejér kernel with coefficients $f_M$, and $V_L=2K_{2L}-K_L$. The polynomial in (1) is exactly $(A_N^+-A_j^-)(1-V_L*)K_H*\Phi$, with $1-V_L*$ denoting identity minus convolution.

**Upper cutoff.** On $[0,1]$ we have $F(u)=u+\sum_{r\ge0}P(\beta^{r+u})/\beta^{r+u}$. Each summand is $2b$-Lipschitz there. Splitting at $r=\lceil\ln(1/h)/b\rceil$ bounds the modulus on that interval by $h(6+2\ln(1/h))$ for $0<h\le1/2$. Splitting a circular increment at the seam yields $h(8+2\ln(1/h))$ by concavity. Since $K_M(t)\le\min(M,1/(4M t^2))$ for $|t|\le1/2$, integration at the split $1/M$ gives
$$
 \|K_M*F-F\|_\infty\le(10+\ln M)^2/M\quad(M\ge2).
$$
An interval average of the derivative uses two endpoint values, so the error from $K_H$ in the difference of averages is at most $2(1+2/(b\delta_N))(10+\ln H)^2/H<1$ for the stated $N$.

**Lower cutoff.** We record bounds to avoid assuming cancellation in the low frequencies. The estimate $\|K_M'\|_1\le4\pi M$ follows from $K_M=|\sum_{l=0}^{M-1}e(lt)|^2/M$ and Cauchy–Schwarz. Therefore $\|V_L'\|_1\le20\pi L$ and $\|V_L\|_1\le3$. Truncate the formula for $F$ on $[0,1)$ before $r=\lceil\ln L/b\rceil$. The remainder has sup norm at most $3/L$, the truncated derivative is bounded by $1+2b\lceil\ln L/b\rceil$, and the periodized truncation has a seam jump of at most $6/L$. Using $\|V_L\|_\infty\le5L$ for that jump, $\|F\|_\infty\le4$ and convolution of the remainder with $V_L'$ gives
$$
 \|V_L*\Phi\|_\infty\le 1000(1+\ln L).
$$
Now $G=V_L*K_H*\Phi$ equals $V_{2L}*G$ by Fourier support. Hence $\|G'\|_\infty\le40000\pi L(1+\ln L)$. Its two averages differ by at most $(\delta_N+\delta_j)\|G'\|_\infty<1$ for $j\ge N/2$. Combining the two errors proves (1).

## 4. Where the Riemann hypothesis enters and where it does not

The [functional equation](https://dlmf.nist.gov/25.4) $\zeta(z)=X(z)\zeta(1-z)$ gives the exact identity
$$
 C_k e(k u_*)=\frac{4X(z_k)}{b z_k}\,e(k\log_\beta(K/2))\,(1-2^{z_k-1})\zeta(1-z_k).
$$
This removes the Euler factor of 2. The remaining values are on the line of real part 1, interpreted by analytic continuation. Even very strong bounds on their magnitudes do not supply the required cancellation after multiplication by the phase and the functional-equation factor. The derivation itself needs no zero-location assumption. The target retains the same $K$ across all bands.

## 5. A finite odd-prime version under RH

Assume the Riemann hypothesis, as included in the [reported extended RH formalization](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). Put $Y=H(\ln H)^4$, and let $W(y)$ be 1 up to $Y$, then $\ln(eY/y)$ up to $eY$, then zero, where $e=\exp(1)$. In the last displayed identity replace $(1-2^{z_k-1})\zeta(1-z_k)$ by
$$
 Q_k=\exp\left(\sum_{p\ \mathrm{odd\ prime}}\ \sum_{r\ge1,\ p^r\le eY}
 \frac{W(p^r)}{r p^{r(1-z_k)}}\right).
$$
Denote the resulting real band sum by $Z_{\rm odd}(j,N)$. Then
$$
 |Z_{\rm odd}(j,N)-Z(j,N)|<1,\qquad
 \text{first failure at }N\Longrightarrow
 Z_{\rm odd}(j,N)>(N-j)/3-15 \quad\text{for every allowed }j.
$$
In this formulation a single phase, all odd primes up to a finite bound, and the ordinary Riemann hypothesis suffice for the reduction. The required upper estimate on one of these sums is still open.

**Error calculation.** Write $s=\sigma-it$, $t=2\pi k/b$, $\sigma\ge1$. Apply the smoothed explicit formula to $-\zeta'/\zeta(s+w)$ with kernel
$$
 D(w)=Y^w(\exp(w)-1)/w^2.
$$
For specificity, Perron inversion on $\Re w=2$ gives the sum $\sum_n W(n)\Lambda(n)n^{-s}$. Shifting left gives
$$
 -\zeta'/\zeta(s)+D(1-s)-\sum_\rho D(\rho-s)-\sum_{l\ge1}D(-2l-s).
$$
This is the usual [logarithmically smoothed contour argument](https://openmaths.org/courses/NT-ZETA/NT-ZETA-18.html) with a unit-width taper in the log coordinate. For a fixed left boundary with $\Re(s+w)$ a negative odd integer, use heights avoiding zero ordinates by $\gg1/\ln T'$ as $T'\to\infty$, so the standard local partial fraction estimate gives $O(\ln^2 T')$ on the horizontal segments. The quadratic denominator removes these segments. The functional equation bounds the left integral by an exponentially decreasing factor in the distance moved, times at most logarithmic growth, as that boundary recedes. No zero lies at $s$ under RH.

For $t\ge10$, the [completed zeta function](https://dlmf.nist.gov/25.4) and its Hadamard product paired about the critical line give
$$
 \sum_{\rho=1/2+i\gamma}\frac{3/2}{9/4+(\gamma+t)^2}
 =\Re(\xi'/\xi)(2-it)\le4\ln t.
$$
Indeed the two rational terms cost at most 2, the Euler logarithmic derivative at most 1, and $\Re\psi(1-it/2)\le\ln t+2$ by splitting the [digamma series](https://dlmf.nist.gov/5.7) at $\lfloor t\rfloor$. Hence the sum of $1/(1/4+(\gamma+t)^2)$ is at most $24\ln t$. Integrating the smoothed formula over $1\le\sigma<\infty$ gives the branch of $\log\zeta(1-it)$ continued horizontally from the right. The total log error is bounded by
$$
 \frac{48\ln t}{\sqrt Y\ln Y}+\frac{2}{t^2\ln Y}
 +\frac{2}{\ln Y}\sum_{l\ge1}Y^{-2l-1}.
$$
This uses $|D(w)|\le2Y^{\Re w}/|w|^2$ on the left half-plane. Omitting 2 from the prime sum and removing its full Euler factor adds at most $2/Y$ from its powers above $Y$. Since $t<16H$, $\ln H>400000$ and $N>10^6$, the log error is at most $100/\sqrt Y+2/(t^2\ln Y)$.

For $t\ge10$ the integral comparison of the Dirichlet series at $\lceil t\rceil$ with its tail integral gives $|\zeta(1-it)|\le1+\ln\lceil t\rceil+1/t+|1-it|/\lceil t\rceil\le4\ln H$ here. Thus the odd part has modulus at most $6\ln H$. Exponentiation costs at most twice the log error times this modulus. From the functional equation, $|X(it)|^2=t\tanh(\pi t/2)/(2\pi)$, so $|4X(z_k)/(b z_k)|\le2/\sqrt k$. Including both frequency signs and $|U_N^+-U_j^-|\le2$, the error in the real sum is bounded by
$$
 96\ln H\sum_{L<k<H} k^{-1/2}
 \left(\frac{100}{\sqrt Y}+\frac{2}{k^2\ln Y}\right)
 \le\frac{19200}{\ln H}+128 L^{-3/2}<1.
$$

The error is in the signed sum $S$, whose coefficient in the balance formula is $-3/2$. At the stated cutoffs the displayed upper bound is even below 0.05.

## Diagnostics

Run [zeta_check.py](zeta_check.py) with mpmath and NumPy. It checks 5,550 one-sided tent inequalities with rational arithmetic, using a 500-step rational approximation to $K$. It compares $F$ from the tent definition to its zeta series at four arguments. At 512 positive frequencies the largest absolute discrepancy in that comparison was below 0.000224. The functional-equation conversion at $k=1,5,20,100,512$ agreed to within $10^{-8}$ in the unnormalized numerator. Using the much smaller illustrative taper $Y=100000$ gave relative errors below 0.0006 at those samples. These are numerical diagnostics, not a computation of a full band at the theorem's cutoffs or a proof of cancellation.
