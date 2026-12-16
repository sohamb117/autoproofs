# Shorter gaps between exact first-failing multipliers

Research draft for independent review. This uses a two-coordinate determinant at 3 inspired by [the small hyperplane calculation](uniform.md) and a weighted version of [the swap argument](additive.md). The proof below is elementary. No conjecture about primes or heights is assumed.

Write $d_0=7a$, $2d_{i+1}=3d_i+w_i$, $w_i=d_i\bmod2$. First failure occurs when $1+\sum_{i<j}(3w_i-1)$ first reaches zero. In particular $a=1$ is the actual question. Logs in the proof are natural.

## Result

Put $X=64^D$, $\delta=\exp(-400)$ and $k=\lfloor X^\delta\rfloor$. Apart from $O(X^{1-\delta/6})$ exceptional integers in $[X,64X)$ the following holds simultaneously for all $N\equiv1\bmod3$, all $1\le L\le k$, and every surviving length-$L$ prefix starting in 1.

Choose any odd representative $a_0$ of the multiplier class realizing the prefix. Let $Q=2^{N-L}$, $h=1+\sum_{i<L}(3w_i-1)$ and let $A$ be the set of $z\bmod Q$ for which $a=a_0+2^Lz$ has first failure at $N$. Then
$$
 |A|=\frac h{N-L}\binom{N-L}{(N-L-h)/3}.
$$
For every circular interval $I$ of $R\ge Q\,2^{-k}$ consecutive integers modulo $Q$,
$$
 \frac{|A\cap I|}{|A|}\ =\ (1+o(1))\,\frac{R}{Q}. \tag{1}
$$
In particular take $a_0=1$ if 7 survives $L$ steps, and $I=\{1,\ldots,Q/2^k\}$. This gives first-failing multipliers
$$
 1<a\le 1+2^{N-k},\qquad a\equiv1\bmod 2^L.
$$
The number of leading bits saved grows as a positive power of the horizon on a density-one set of admissible horizons. The exponent is extremely small, so this comparison is asymptotic. [The earlier estimate](additive.md) saves order $\ln X\ln\ln X$ at every horizon, permits longer prefixes and allows arbitrary odd steps.

## 1. Frequency words

The inverse parity rule $7a\equiv-\sum_{i<N}w_i2^i3^{-i-1}\pmod{2^N}$ follows by iteration. Reading the first bit, multiplying by 3, adding it and dividing by 2 proves sufficiency by induction. This also proves uniqueness modulo $2^L$ of the prefix class.

For $|u|\le 2^k$, let $t_i(u)$ be the centered integer representative in $[-2^{N-i-1},2^{N-i-1})$ of
$$
 u(7\cdot3^{i+2})^{-1}\pmod{2^{N-i}}.
$$
Use the five-symbol word
$$
 e_i(u)=\frac{t_i(u)-3t_{i+1}(u)}{2^{N-i-1}}\in\{-2,-1,0,1,2\}.
$$
Integrality follows by reduction and the magnitude is at most $5/2$. Put $x_i=t_i/2^{N-i}$. Thus $e_i=2x_i-3x_{i+1}$.

Let $j_0=\lceil\log_{64}(4k)\rceil$ and $j_1=\lfloor D/2\rfloor-1$. Use blocks $[i,64i)$ where $i=64^j$, $j_0\le j\le j_1$. All start past the prescribed prefix and end by $\sqrt X$. A block is good at $N$ when its error word distinguishes all integers $|u|\le2^k$, including zero.

## 2. A determinant and the cost of large powers of two

Fix a block starting at $i$, of length $\ell=63i$. If it is bad, subtract the recurrences for two colliding frequencies. With $b$ their nonzero difference, $|b|\le2^{k+1}$, this gives
$$
 \Delta t_i=3^\ell\Delta t_{i+\ell},\qquad
 7\cdot3^{i+2+\ell}\Delta t_{i+\ell}=b+2^{N-i}A_N
$$
for an integer $A_N$ with $0<|A_N|\le 8\cdot3^{i+2}$. The upper bound uses $|\Delta t_i|<2^{N-i}$. The lower bound follows because $|b|<3^{i+2+\ell}$.

Suppose the same block is bad at $N+s$, $1\le s\le64i$, with witnesses $b',A_{N+s}$. Elimination gives
$$
 3^{i+2+\ell}\mid 2^s A_{N+s} b-A_N b'.
$$
The absolute value is at most $2^{k+1}(2^{64i}+1)8\cdot3^{i+2}<3^{i+2+\ell}$ for large $X$. Hence the determinant is zero. Taking valuations, including the possible 2-part of $A_N$, gives
$$
 s\le v_2(A_N)+v_2(b')\le 3+(i+2)\log_2 3+k+1<2i.
$$
This is why the block length grows with its starting index. Dropping $v_2(A_N)$ would not be justified.

In each aligned interval of $64i$ consecutive horizons, all bad horizons for this block are therefore covered by at most three aligned children of length $i$. For uniform integer $N\in[X,64X)$ reveal its base-64 digits from high to low. Given the digits above position $j$, the chance of selecting one of these three marked children is at most $3/64$. Badness implies selection. For any prescribed $r$ block positions the probability all are bad is at most $(3/64)^r$ by conditioning on the digits in descending order, using the marked children as upper bounds.

For each $p\ge j_0$ up to the number of blocks, the chance at least half of the first $p$ blocks (in increasing order of $j$) are bad is at most $2^p(3/64)^{p/2}\le2^{-p}$. Summing gives $O(2^{-j_0})=O(X^{-\delta/6})$. Elsewhere the good indices $G$ satisfy
$$
 S=\sum_{j\in G}\frac1{\ln(64^{j+1})}>45
$$
for large $D$. Indeed the number of good positions in a prefix of size $p$ is at least $(p-j_0)_+/2$. Summation by parts for decreasing weights therefore gives at least half the sum after skipping the first $j_0$ terms, tending as a lower bound to $\ln(1/(4\delta))/(2\ln64)>47$.

## 3. Conditioning on first failure with bounded loss

Draw the remaining $m=N-L$ digits independently with probability $1/3$ of 1. Conditional on first hitting zero at the end the words are uniform since their digit count is fixed. For a walk started at integer $r>0$ the probability of first hitting zero at time $n$ is
$$
 p_n(r)=\frac rn\Pr\{\mathrm{Bin}(n,1/3)=(n-r)/3\},
$$
interpreted as zero if impossible. For example the first-passage series from 1 satisfies $F=z(2+F^3)/3$ by decomposition into three successive downward passages after an up step. The series from $r$ is $F^r$ and coefficient extraction by Lagrange inversion gives the formula. This proves the cardinality above. By Stirling's bounds $p_m(h)\gg h m^{-3/2}$ since $h\le 2k+1=o(\sqrt m)$ and the residue is admissible. Also $p_n(r)\ll r n^{-3/2}$ uniformly by the maximum binomial mass.

Consider the normalized Fourier coefficient $\Phi(u)=|A|^{-1}\sum_{z\in A}\exp(2\pi\mathrm i uz/Q)$. By the inverse parity rule its phase is a constant times the product of individual digit phases. At positions $i,i+1$ swapping 10 with 01 changes the angle by $\pm 2\pi x_i$ modulo $2\pi$.

Kill paths reaching zero before the end. Measure a transition matrix $M$ by the largest row sum $\sum_s|M_{rs}|(s+3)/(r+3)$. A single step has norm at most 1 by zero drift and killing. A pair in the early part has row sum at most
$$
 1-\frac49(1-\cos(\pi x_i))\le\exp(-16 x_i^2/9).
$$
Indeed for $r\ge2$ both mixed orders reach $r+1$ and have equal probability $2/9$. Combining their phases costs the cosine factor, with weight ratio $(r+4)/(r+3)\ge1$. At $r=1$ only paths starting with 1 survive the first step and the weighted sum is $(8+2\cdot5)/(9\cdot4)=1/2$. The exponential bound follows from $1-\cos(\pi x)\ge4x^2$ for $|x|\le1/2$, by concavity of sine on $[0,\pi/4]$.

Use the pairs with starts in the union of good blocks and their one-index right translates, choosing whichever parity of starts carries more of the squared distances. This gives disjoint pairs. For clarity, take the union of all indices in good blocks with the set of their successors, then split this union by parity. By Cauchy or weighted convexity,
$$
 \sum_{i\text{ in good blocks}} e_i^2
 \le\sum_{i\text{ in good blocks}}(10x_i^2+15x_{i+1}^2)
 \le 50\sum_{i\text{ selected}} x_i^2 .
$$
Stop using matrices just after the early pairs. The remaining continuation from height $r$ has absolute Fourier mass at most $p_n(r)\ll (r+3)m^{-3/2}$ since $n\ge m/2$. Dividing by $p_m(h)$ costs only an absolute constant after the initial weight $h+3$ is included. Hence
$$
 |\Phi(u)|\ll \exp\left(-c\sum_{j\in G}K_j(u)\right),
 \qquad c=8/225,
$$
where $K_j$ counts nonzero errors on block $j$.

## 4. Summing the low frequencies

Use Hölder with weights $\theta_j=1/(S\ln(64^{j+1}))$ summing to 1. Injectivity on each good block and the zero word for frequency zero give
$$
 \sum_{0<|u|\le2^k}|\Phi(u)|
 \ll\prod_{j\in G}\left[(1+4e^{-c/\theta_j})^{63\cdot64^j}-1\right]^{\theta_j}=o(1).
$$
Indeed $cS>1.6$ so each bracket is $O((64^{j+1})^{-0.6})$ uniformly. The subtraction of 1 is essential.

For an interval of length $R$ set $M=\lfloor R 2^{-k/2}\rfloor$. Convolve interval indicators of lengths $R-M+1$ and $M$, divide by $M$ and translate to fit inside it. For a majorant use lengths $R+M-1$ and $M$ and align the plateau with the interval, using the constant 1 if $R+M-1>Q$. The means are $(1+o(1))R/Q$ and by summing geometric series the Fourier coefficients relative to the means are at most $\min(1,Q^2/(2RM|u|^2))$ on nonzero centered representatives. To make the high-frequency tail negligible at the shortest length, use the preceding argument with the frequency cutoff $2^{3k}$ instead of $2^k$ and $j_0=\lceil\log_{64}(12k)\rceil$ instead of $\lceil\log_{64}(4k)\rceil$. All estimates are unchanged since $3k\le i/4$, $j_0/D\to\delta$, and the prefix bound is still $L\le k$. The remaining relative tail is $O(2^{5k/2}2^{-3k})$ by $|\Phi|\le1$. Fourier inversion proves (1).

The result controls gaps and gives no positive lower bound for the least multiplier. The construction of $I$ excludes 1 explicitly. It therefore does not settle survival of 7.
