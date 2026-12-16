# A Fourier separation obstruction including the zero class

Research proof for independent review. This strengthens [the single-class maximum estimate](reverse_sparse.md). The analytic input there and in [the swap estimate](additive.md) is [Evertse and Ferretti, Theorem 1.2 and (1.7)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4). The new steps are a choice of measure on actual first failures and a reconstruction across nested branches. No GRH assumption is needed. No claim of priority is intended.

## Statement for multiplier one

Use $T(d)=\lceil3d/2\rceil$, initial height one, increment $3(d\bmod2)-1$. Fix $N\equiv1\bmod3$, $Q=2^{N-4}$, and let
$$
 A=\{z\bmod Q:7(1+16z)\text{ has its first zero height at }N\}.
$$
These seeds share the initial word 1110 and height 6. Write
$$
 B=\lfloor 2.99 N^{.202}\rfloor,\qquad
 U=\exp(.0003\ln N\ln\ln N),\qquad
 j=\lfloor\sqrt N\rfloor.
$$
For a nonzero complex function $f$ on $\mathbb Z/Q$, let $S$ be its Fourier support size and $M$ the maximum number of supported frequencies in **any** one class modulo $2^B$. Include the zero class, and include the constant coefficient if present.

**Claim.** For every sufficiently large such $N$, if $M\le U$ and seven survives through $4+j(\lfloor\log_2 M\rfloor+1)$ steps, then
$$
 \boxed{|f(0)|\le 2\sqrt{2}\, M\sqrt S\ \max_{z\in A}|f(z)|.} \tag{1}
$$
In particular, given survival of seven through $N^{.51}$, a test vanishing on the first-failure set and nonzero at multiplier one must have more than $U$ frequencies *in some single class*. This includes complex tests, tests with nonconstant low-conductor terms, and every test of polynomial total support. No sign or size restriction on individual coefficients is imposed.

The survival hypothesis must be retained. If a prefix already halts, the corresponding cylinder is absent from $A$. The result also holds centered at any other seed in this family with its own surviving prefix, by translation. It is an obstruction to a proof method, not evidence that seven fails.

## 1. A distribution with a uniform initial word

Let $D=(\lfloor\log_2 M\rfloor+1)$. At stage $l=0,\ldots,D-1$ restrict to the branch $z=0\bmod 2^{lj}$, agreeing with seven to time $4+lj$. Take its subbranch with the next $j$ parity bits all ones. This exists because the map from residues to parity words is bijective by successively reducing modulo 2 and applying $T$. In coordinates,
$$
 z=2^{lj}(b_l+2^j y),\quad 0\le b_l<2^j,\quad y\bmod 2^m,\quad m=N-4-(l+1)j.
$$
The new height $h$ is at least $2j+1$ and at most $1+2(4+Dj)=o(N)$. Now choose the next $j$ bits uniformly and independently. Every such extension stays positive. Conditional on those bits choose a uniform completing word that first reaches zero at time $N$. With $a$ ones among the fair bits the remaining height is $h'=h+3a-j$ and the length is $m'=m-j$. We have $1\le h'\le m'/100$ eventually and $m'-h'$ is divisible by 3. Completions exist, for example all the remaining required ones followed by zeros. This defines a probability $\mu_l$ on $y$ supported on points of $A$ under the displayed embedding. Its first $j$ low binary digits are uniform. We do not claim $\mu_l$ is uniform over the entire first-failure set.

For $\phi_l(u)=\mathbb E_{\mu_l}\exp(2\pi iuy/2^m)$ we prove uniformly
$$
 \sum_{c\bmod 2^B}
 \max_{\substack{u\equiv c\bmod 2^B\\ u\ne0\bmod 2^m}}|\phi_l(u)|
 \le \exp(-.00035\ln N\ln\ln N) \tag{2}
$$
eventually, interpreting empty maxima as zero. The exception inside the maximum is just the constant frequency.

**Nonzero classes.** For any fixed fair word, $y=y_0+2^j v$ and the random $v$ is uniform on a first-hit set with odd seed coefficient 7 and length $m'$. The absolute conditional coefficient is the corresponding Fourier magnitude at $u\bmod 2^{m'}$. Since $B\le3\lfloor(m')^{.202}\rfloor+2$ eventually, the sum of the maxima over the nonzero classes is bounded by [equation (1) of the reverse estimate](reverse_sparse.md). Indeed each coarse maximum is at most the sum of its finer maxima, and none of those finer classes contains zero. Averaging over the fair word preserves the bound by convexity. This costs $O(\exp(-.0004\ln m'\ln\ln m'))$.

**The zero class.** We bound every nonconstant frequency separately. Write it in lowest terms as $u/2^m=v/2^d$ with $v$ odd. If $d\le j$, uniformity gives zero. Otherwise the [swap phase estimate, sections 1 and 2](additive.md) applied to the first $d$ positions gives at least
$$
 (.159/4-o(1))\ln d\ln\ln d
$$
disjoint adjacent pairs with mixed-order phase difference at distance at least $1/5$ from an integer. The inverse parity formula gives these phases with an odd multiplier, just as in that estimate. Drop a possible pair straddling the fair-word boundary. This pair selection is independent of the word and its counts.

For clarity, split the expectation according to the number $a$ of fair ones. On the first segment use independent fair bits and impose count $a$ without dividing by its probability. On the second segment use independent bits with parameter $p=(m'-h')/(3m')\in[.33,1/3]$ and impose first hit at the last step. Divide only by this second event's probability, at least $1/(m'(m'+1))$ by the cycle lemma and the mode bound. The character of a word factors over its positions up to a constant unit phase, by inversion modulo $2^m$. The first segment transition can track the count, the second tracks height. On each retained pair the absolute row sum is bounded by
$$
 1-2p(1-p)(1-\cos(\pi/5))<1-.08
$$
using $p=1/2$ on the fair segment. Indeed the mixed orders have the same output and cancel in part. Killing one mixed order can only decrease the upper bound obtained using $\cos(\pi/5)>1/2$ for their combined magnitude. Other steps cost at most one. Endpoint restrictions cost no extra factor. Summing over $a$ costs at most $j+1$. Thus the coefficient is bounded by
$$
 (j+1)m'(m'+1)\exp[-(.08\cdot .159/4-o(1))\ln d\ln\ln d].
$$
Since $d>j$, this is at most $\exp(-.001\ln N\ln\ln N)$ eventually. This single uniform maximum and the preceding sum prove (2).

## 2. Control of every all-ones subbranch

Let $g_l(y)=f(2^{lj}(b_l+2^j y))$ and let $C_{l,r}$ be its Fourier coefficients with normalized counting measure. Its frequencies are obtained by reducing the original frequencies modulo $2^m$ and combining coefficients with phases. At most $M$ frequencies remain per class modulo $2^B$. In the Gram matrix of these characters for $\mu_l$, the diagonal is one and the off-diagonal absolute sum in every row is at most $M$ times (2), eventually less than $1/2$. This follows by subtracting the row frequency, which permutes the classes. Hence, writing $\epsilon=\max_{z\in A}|f(z)|$,
$$
 \sum_r|C_{l,r}|^2\le 2\mathbb E_{\mu_l}|g_l|^2\le 2\epsilon^2.
 \tag{3}
$$
One may expand the square and use $2|xy|\le|x|^2+|y|^2$ on off-diagonal terms.

## 3. Recovering the value at zero

At stage $l$ group the original support by frequency modulo $2^{N-4-lj}$. For each group $V$ write $a_V$ for the sum of its original Fourier coefficients. At stage zero the groups are singletons and $f(0)=\sum_V a_V$. Grouping one stage further merges groups $V$ into parents $W$. By direct substitution
$$
 C_{l,W}=\sum_{V\subset W}\eta_V a_V,\qquad
 \eta_V=\exp(2\pi i b_l v /2^{N-4-lj})\quad(v\in V).
$$
Here $C_{l,W}$ uses the residue of $W$ as its frequency. Every parent contains at most $M$ original frequencies since all these moduli are multiples of $2^B$.

Start at the coarsest stage $D$, where $f(0)=\sum_W a_W$ still holds. Descend from $l=D-1$ to zero. For each weighted parent $w_W a_W$ choose a child $V_*$ containing the most original frequencies. Use the identity
$$
 w_W a_W=\frac{w_W}{\eta_{V_*}}C_{l,W}+
 \sum_{V\subset W} w_W(1-\eta_V/\eta_{V_*})a_V.
$$
The largest child disappears. Every child still carrying weight has at most half its parent's original size, and its weight at most doubles in magnitude. After $D$ descents no child remains since $2^D>M$. After $t$ descents the next extracted combination has at most $S$ terms with coefficients of magnitude at most $2^t$. By Cauchy–Schwarz and (3) it costs at most $2^t\sqrt{2S}\epsilon$. Summing gives $(2^D-1)\sqrt{2S}\epsilon$. Since $2^D\le2M$, (1) follows.

## Consequences and limitations

No Fourier support bound is imposed on the first-failure indicator itself. Equation (1) controls tests with many frequencies spread among different classes, including arbitrary coefficients, without a positivity assumption. For example a normalized test $f(0)=1$ with $S\le N^a$ must take magnitude at least $1/(2\sqrt2 N^{3a/2})$ on some exact first failure. Translating the set by half the full period gives the corresponding result for the opposite sign of the [primitive trace](primitive_trace.md), since a half-period translation preserves every prescribed short prefix.

The proof allows small values on the failure set, and it concerns additive frequencies of multiplier tests. It does not rule out a cancellation proof using all primitive Dirichlet characters, nor does it show that $0\in A$ or that $0\notin A$. The asymptotic onset is not explicit.

[Finite checks](check_all_frequencies.py) construct four exact distributions on 2,918 total first-hit points and test 500 complex reconstructions numerically. They exercise the finite identities, not the asymptotic Gram estimate. See also the [Dirichlet-character extension and trace approximation bounds](dirichlet_separation.md).
