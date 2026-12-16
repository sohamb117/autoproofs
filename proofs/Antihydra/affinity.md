# A uniform primitive character saving and a limit on absolute values

This is an elementary estimate for the positive test of [the ratio calculation](ratio_shell.md). It uses the zero formula only to identify a coset sum. It does not determine Antihydra survival.

## What cannot suffice

Use $G=(32/27)^{1/3}$, $w_i=T^i(d)\bmod2$ for $T(d)=\lceil3d/2\rceil$, $E_n=\sum_{i<n}w_i$, $W_n=(4/3)^n2^{-E_n}$. For $5\le t\le k$ and $q=2^{2k}$ define
$$
 f_t(d)=\mathbf1_{d\equiv7\bmod 2^t}(-1)^{w_{2k-1}}\sqrt{W_{2k-1}(d)},\quad
 c_{t,\chi}=\widehat f_t(\chi),\quad m_t=2^{1-t}W_t(7).
$$
Fourier coefficients and norms use uniform probability on odd residues. Only primitive characters occur by the last bit, and $\sum|c_{t,\chi}|^2=m_t$ since each free weight averages one.

Let $\mathcal C_s$ partition the primitive characters modulo $q$ by allowing twists of conductor dividing $2^s$. With $Z_\chi$ from the ratio calculation set $a_\chi=c_{5,\chi} Z_\chi$. Define
$$
 A_t=\sum_{C\in\mathcal C_k}
 \left(\sum_{B\in\mathcal C_t,\ B\subseteq C}
 \left|\sum_{\chi\in B}a_\chi\right|\right)^2.
$$
The actual positive test is $A_k=W_k(7)$, with target $A_k\le G^k$ at $k\equiv1\bmod3$. We prove
$$
 \boxed{ A_t\ge m_t\,2^{15\lfloor(k-t)/160\rfloor}. } \tag{1}
$$
Thus at $k\ge30000$, even grouping **all** twists through $t=\lfloor k/150\rfloor$ before taking absolute values gives $A_t>4G^k$. All smaller groupings are at least as large by the triangle inequality. Indeed $m_t\ge2\cdot3^{-t}$, $\log_2 3<1.585$, $\log_2 G<.082$ and
$$
 30000\left(\frac{15}{160}\frac{149}{150}-\frac{1.585}{150}-.082\right)>16.
$$
For $t=5$ the 40-step version below already gives $A_5>G^k$ from $k=1565$. These comparisons use the full zero sums. At $k\ge30000$ the conclusion $A_t>G^k$ for $t\le\lfloor k/150\rfloor$ also holds with the truncated sums. The absolute change in $\sqrt{A_t}$ is bounded by the sum of absolute errors over all characters. By Parseval and the tail bound in [the conductor derivation](conductor_branch.md), this is at most $2^k\,96j(1+T_j^2)(3j/T_j)^{2j}<1$ for $j=2k$, $T_j=16j^2$.

## From cancellation of individual characters to the obstruction

For $\chi\in B\in\mathcal C_t$ the exact twist identity gives
$$
 \sum_{\psi\in B}a_\psi=2^{t-1}\chi(7)c_{t,\chi}.
$$
Indeed the twists modulo 32 remove all unwanted prime terms as in the ratio calculation, and the remaining sum enforces $d=7\bmod 2^t$. The magnitude of $c_{t,\chi}$ is constant on $B$. Thus $A_t=\sum_{C\in\mathcal C_k}(\sum_{\chi\in C}|c_{t,\chi}|)^2$.

There are $2^{k-1}$ outer cosets. We will prove
$$
 \boxed{\max_\chi |c_{t,\chi}|
 \le \sqrt{m_t/2^{k-1}}\; 2^{-(15/2)\lfloor(k-t)/160\rfloor}.} \tag{2}
$$
Since $\sum |c_{t,\chi}|\ge m_t/\max |c_{t,\chi}|$, Cauchy–Schwarz over outer cosets gives (1). In particular the individual saving forces a large absolute sum.

## Splitting into two measures

Set $M=2^k$. On $1+Mz$ a primitive character is $e(bz/M)$ for odd $b$, with $e(x)=\exp(2\pi ix)$. This follows by multiplication modulo $M^2$ and nontriviality at $1+q/2$. Write each input as $u+Mz$, $1\le u<M$ odd. After $k$ steps the new input is $T^k(u)+3^k z$. Define on residues modulo $M$
$$
 g(v)=(-1)^{w_{k-1}(v)}\sqrt{W_{k-1}(v)},\qquad
 \rho(r)=\left|M^{-1}\sum_{v\bmod M}g(v)e(-rv/M)\right|^2.
$$
Averaging first over $z$, then taking absolute values over $u$, gives
$$
 |c_{t,\chi}|\le \sqrt{m_t/2^{k-1}}
 \sum_{u\ {\rm odd}}\sqrt{P(u)\rho(b3^{-k}u^{-1})},\qquad
 P(u)=\frac{\mathbf1_{u\equiv7\bmod 2^t}W_k(u)}{2^{k-1}m_t}.
$$
Both are probability measures. The sum is their Hellinger affinity after the indicated permutation. The key is that this permutation respects the full nested sequence of residue classes modulo powers of two.

Under $P$, after fixing the first $t$ bits, the conditional probabilities of the two child classes at every split are $1/3,2/3$ in some order. This follows from the triangular parity bijection. For $\rho$, use the inverse formula $v=-\sum_{h<k}w_h2^h3^{-h-1}\bmod M$. Factoring the sum over independent bits gives
$$
 \rho(r)=\mathbf1_{r\ {\rm odd}}\prod_{i=2}^k p(y_i),\qquad
 y_i=\frac{r3^{i-k-1}\bmod 2^i}{2^i},\qquad
 p(y)=\frac12+\frac{\sqrt2}{3}\cos(2\pi y).
$$
At each step the possible next phases are $y'=3y/2\bmod1$ and $y'+1/2\bmod1$. Their probabilities sum to one. In particular all the factors really are conditional probabilities. The last-bit sign accounts for the restriction to odd frequencies.

## Certified contraction

Starting with $V_0(x)=1$, define $V_{n+1}(x)$ by forming
$$
 a=\sqrt{p(x)/3}\,V_n(3x/2),\qquad
 b=\sqrt{p(x+1/2)/3}\,V_n(3(x+1/2)/2),
 \qquad V_{n+1}(x)=\max(a+\sqrt2 b,\sqrt2 a+b).
$$
All arguments are reduced modulo one. Here $x$ is one candidate child phase. The two choices allow either assignment of the prefix probabilities, independently at every node. Induction bounds the affinity of the next $n$ free levels by $\sup V_n$. The forced initial levels cost at most one. Uniform block bounds multiply by conditioning at block boundaries, and a remaining partial block costs at most one by Cauchy–Schwarz.

[The integer certificate](check_affinity.py) gives
$$
 \sup V_{40}<.295,\qquad
 \sup V_{160}\le .0054166938<2^{-15/2}.
$$
For reproducibility it uses 8192 closed cells on the unit circle. In cell $i$ the first child image is covered by cells $\lfloor3i/2\rfloor$ and the next one. The other image shifts this pair by half the grid modulo the grid size. The probability at the midpoint uses the degree-20 cosine polynomial after reflection, with $355/113$ for $\pi$ and $1.414213562$ for $\sqrt2$. Machin's formula and alternating series bound the former error by $3\cdot10^{-7}$ and squaring bounds the latter by $10^{-9}$. Taylor's remainder is below $10^{-8}$. Add $10^{-6}+1.6/8192$ to both approximate probabilities, allowing also for half a cell by the derivative bound. Each square root and subsequent update is rounded up on a $10^{-10}$ grid. Integer comparisons verify the two exponential thresholds. For the 40-step comparison use $m_5=4/243$, $b=\lfloor(k-5)/40\rfloor\ge39$, $k\le40b+44$.

[Direct FFT checks](test_affinity_fft.py) for $6\le k\le10$ test the suffix product, the partial grouping with arbitrary nuisance prime weights, and the character bound before contraction. The certificate itself needs only the Python standard library.

The obstruction leaves open bounds exploiting cancellation **between** the inner sums within an outer coset. It does not exclude other choices of weights or partitions.
