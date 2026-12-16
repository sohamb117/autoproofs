# Separation by Dirichlet characters on the actual multiplier group

This extends [the additive argument](all_frequencies.md) to the character group used in [the Dirichlet zero trace](primitive_trace.md). The high-conductor estimate uses [the two-piece forest sum](cubic_trace.md), with the tail beyond the conductor held fixed. The low-conductor estimate uses the swap argument based on [Evertse and Ferretti](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4). No location of zeros is needed for this obstruction.

## Result

Set $G_t=\{a\bmod2^N:a\equiv1\bmod2^t\}$ for $4\le t\le N$. Use $N\equiv1\bmod3$ and let $F$ consist of the $a\in G_4$ for which $7a$ first reaches zero height at $N$ in the shifted formulation. Thus $F=1+16A$ for the additive set. For $f=\sum_\chi c_\chi\chi$ on $G_4$, combine equal restrictions first and retain the $S\ge1$ nonzero coefficients. Put
$$
 C=\lceil .792 N\rceil,\quad M=\max_\psi\#\{\chi:c_\chi\ne0,\ \chi|_{G_C}=\psi\}.
$$
Here $\psi$ ranges over all characters of $G_C$, including the trivial one. All characters on $G_4$ extend to Dirichlet characters on odd residues, for instance by the decomposition into the sign and powers of 5. Equivalently use 17 as a generator of $G_4$ since $v_2(17^{2^r}-1)=4+r$ by squaring. Number the Fourier modes by $k$ with $\chi(17)=\exp(2\pi i k/2^{N-4})$. Equal restrictions to $G_C$ mean equal indices modulo $2^{N-C}$.

For all sufficiently large $N$ suppose
$$
 M\le\exp(.0003\ln N\ln\ln N)
$$
and seven survives through $4+\lfloor\sqrt N\rfloor(\lfloor\log_2 M\rfloor+1)$ positions. Then
$$
 \boxed{|f(1)|\le 2\sqrt{2}\,M\sqrt S\,\max_{a\in F}|f(a)|.} \tag{1}
$$
In particular one may choose **one arbitrary character from every class** among the $2^{N-C}$ restriction classes. A function supported on such a set cannot vanish on $F$ and take a nonzero value at 1. The count alone is insufficient for an arbitrary selection of $2^{N-C}$ characters, since they might concentrate in a single class.

## Measures on the all-ones branches

Use the same $j=\lfloor\sqrt N\rfloor$, $D=\lfloor\log_2 M\rfloor+1$ and the distributions of [the additive proof, section 1](all_frequencies.md). At each stage $0\le l<D$ the branch consists of a coset $a_lG_L$ inside $G_{L-j}$ with $L=4+(l+1)j$. Specifically $a_l=1+16\cdot2^{lj}b_l$. Its first $L$ bits of the parity word are fixed. Follow these by $j$ fair bits, then choose a uniform completion hitting zero for the first time at $N$. Let $\nu_l$ be this measure on multipliers. Its support is contained in $F$, and $L+j=o(N)$ uniformly. For a character not constant on the coset define $c>L$ to be the smallest index with $\chi|_{G_c}=1$.

### Bound at every conductor

Uniformly in these characters,
$$
 |\mathbb E_{\nu_l}\chi|\le \exp(-.001\ln N\ln\ln N) \tag{2}
$$
eventually. If $c\le L+j$ the expectation is zero by uniformity of the fair bits. Otherwise put $d=c-L>j$ and $r=\lfloor d/2\rfloor$. Fix the first $r$ free parity positions. The residual multiplier lies in a coset of $G_{L+r}$. For odd $d$ one needs $2(L+r)\ge c$, which holds since $L\ge4$. Modulo $2^c$, multiplication on $G_{L+r}$ is addition in the coordinate $(a-1)/2^{L+r}$. Hence on the coset the character is a constant phase times an additive character of exact conductor $2^{d-r}$ in the translated coordinate. Indeed its frequency is odd by nontriviality on $G_{c-1}$. This remains true after changing between multiplier and seed by the unit 7.

Here one must account for conditioning costs. Split by the number of fair ones as in the additive proof, using independent fair bits then independent parameter $p=(1-h'/(N-L-j))/3$ on the completion, restricting the fair count and the hit. For fixed count the only denominator is the probability of the hit in the completion, with inverse at most $N(N+1)$. Fix the first $r$ bits under these independent measures **without further division**. Sum their probabilities, at most one for each prescribed count. Apply the additive pair estimate to the remaining $d-r$ positions that affect the character, discarding a pair across the fair boundary if needed. Fair count and current height can be tracked in the transitions. The remaining conductor length is at least $j/2$. The same calculation as in [the zero-class bound](all_frequencies.md) gives at least $(.159/4-o(1))\ln(d-r)\ln\ln(d-r)$ disjoint pairs with contraction at most $1-.08$ each. The polynomial overhead, including the sum over fair counts, is absorbed in (2).

### Stronger bound for $c>C$

Put $s=\lceil c/2\rceil$ and $t=c-s$. Fix the fair word, hence the full word through $L+j$. The remaining $m'=N-L-j$ bits have exactly $k'=(m'-h')/3$ ones. The number of legal completions is
$$
 P=\frac{h'}{m'}\binom{m'}{k'}=2^{(H+o(1))N},\qquad H=\log_2 3-2/3.
$$
This is uniform by $1\le h'=o(N)$ and Stirling. Group completions by the height at $s$ and the final $N-c$ bits. There are at most $(2N+2)2^{N-c}$ groups. In each group the words before $s$ and those from $s$ to $c-1$ combine freely, since the intermediate height and final bits fix all cross-boundary constraints. Ignore empty groups.

For a group of size $P_i$ write the seed residue modulo $2^c$ as $u+2^s3^{-s}v$ for the two pieces using inverse parity. The overall factor from dividing by 7 is constant after extension of the character. Distinct prefixes give distinct $u$ modulo $2^s$, and distinct middle words give distinct $v$ modulo $2^t$. As in [the forest calculation](cubic_trace.md) the matrix after unit row factors has entries $\exp(2\pi i b u^{-1}v/2^t)$ for an odd $b$. Frequencies have multiplicity at most $2^{s-t}$. The unnormalized Fourier matrix thus gives operator norm at most $2^{s/2}$, and a group sum at most $2^{s/2}\sqrt{P_i}$. Sum by Cauchy–Schwarz, divide by $P$, and average over fair words to obtain
$$
 |\mathbb E_{\nu_l}\chi|
 \le 2^{s/2}\sqrt{(2N+2)2^{N-c}/P}
 \le 2^{(1-H)N/2-c/4+o(N)}. \tag{3}
$$

## Reconstruction and the conductor sum

For the restriction of $f$ to $a_lG_L$, combine equal characters on $G_L$. Fix any row of their Gram matrix under $\nu_l$. Off-diagonal ratios are nonconstant on $G_L$. At most $M-1$ are trivial on $G_C$, so their absolute sum tends to zero by (2). For $c>C$ at most $M2^{c-C}$ ratios are trivial on $G_c$, since $G_C/G_c$ has that order. Thus by (3) the remaining row sum is at most
$$
 M\sum_{c>C}2^{c-C+(1-H)N/2-c/4+o(N)}
 \le 2^{[3/4+(1-H)/2-.792+o(1)]N}=o(1).
$$
The bracket without $o(1)$ is below $-.0011$. All row sums are eventually below $1/2$. As in the additive proof the squared sum of the combined coefficient magnitudes is at most $2\max_F|f|^2$.

Finally, grouping at stage $l$ now means restriction to $G_{4+lj}$. Multiplication by $a_l$ weights each child by the well-defined phase $\chi(a_l)$ since $a_l\in G_{4+lj}$. All parents have at most $M$ original frequencies because $4+Dj<C$. The identical descent from coarse groups to fine groups in [section 3](all_frequencies.md) proves (1).

## Scope for the zero trace

The [primitive trace](primitive_trace.md) is a character sum evaluated at the identity of $G_4$. Formula (1) constrains attempts to separate that identity from the multipliers giving the positive first-failure signal. It applies to arbitrary coefficients, including those constructed from zero ordinates. It does not assert that the trace itself vanishes on $F$ or that the full trace has sparse restriction classes. A positive result about the trace at 1 requires more than this obstruction.

## Direct lower bound for approximation of the trace

Let $\tau=1+2^{N-1}$ and let $B_N(a)$ be the [multiplier-dependent zero trace](primitive_trace.md), using the prime-sum definition or, under Dirichlet GRH, real zero ordinates. It changes sign under $\tau$. On $F$ it exceeds $b=.753$, and on $\tau F$ it is below $-b$. The following conclusions do **not** require survival of seven beyond the four prescribed positions.

1. With the restriction-class cap on $M$ above, every character polynomial $f$ satisfies
$$
 \max_{a\in F\cup\tau F}|B_N(a)-f(a)|\ge b(1-o(1)).
$$
There is no restriction on $f$ elsewhere. Indeed take the odd part $g(a)=(f(a)-f(\tau a))/2$. This discards terms, so its nonzero modes all have conductor $2^N$ and none is constant on $G_L$ at stage zero. If the maximum error is $e$, then $\Re g\ge b-e$ on $F$, and $|g|\le1.247+e$ there. Use only $\nu_0$, which needs no other prefix survival. By the Gram bound the combined coefficient vector on that coset has norm at most $\sqrt2(1.247+e)$. By (3) with $c=N$ its mean in absolute value, meaning $|\mathbb E_{\nu_0} g|$, is at most
$$
 \sqrt{2S}(1.247+e)2^{-(H/2-1/4)N+o(N)}=o(1)(1.247+e)
$$
since $S\le M2^{N-C}$. Comparing the two bounds gives the claim. Replacing the target by the signed indicator $\mathbf1_F-\mathbf1_{\tau F}$ gives the sharp asymptotic bound $1-o(1)$, attained to that precision by zero.

2. For approximation on **all** of $G_4$, a bound on total support alone suffices. For every fixed $\delta>0$, if $S\le2^{(H-1/2-\delta)N}$ then
$$
 \max_{a\in G_4}|B_N(a)-f(a)|\ge b-o(1).
$$
Indeed the full uniform coefficient norm of $g$ is at most $1.247+e$ by Parseval using the global error. Now average $g$ over the uniform measure on $F$. Each primitive mode has mean bounded by $2^{-(H/2-1/4)N+o(N)}$ by [the single-forest estimate](cubic_trace.md). Apply Cauchy–Schwarz again. This second result does not require the all-class reconstruction.

Neither approximation bound precludes accurate evaluation at just one point. The large lower bound comes from having to represent both trace signs.

[Multiplicative checks](check_dirichlet_separation.py) verify linearization for conductor exponents 9 through 50 and 300 numerical reconstructions with complex coefficients. They do not test the asymptotic onset of the bounds.
