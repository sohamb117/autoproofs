# Isolating the identity and splitting the central values into disjoint families

The [previous central-value test](ternary_central.md) has an exponentially small global second moment under GRH. Does a high value have to persist on the subgroup near 1? For the following modified trace one can compute the local shape, including a uniform error. A high value is isolated there. In the dual description, a first failure would instead force a large **positive real part in every one of exponentially many disjoint families**.

The pointwise calculation below is unconditional. The global and deletion estimates use Dirichlet GRH as in the [OpenAI statement](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L223-L245), via [Chandee, Corollary 1.1](https://arxiv.org/pdf/0906.4177#page=3) specialized to primitive Dirichlet characters, with gamma parameter 0 or 1. I have not independently audited the reported GRH formalization. The earlier note's citation was corrected because Corollary 1.2 explicitly specifies even characters.

## Setup

Let $H(x)=\lfloor3x/2\rfloor$, $x_i=H^i(8)$, and $E_i$ count even inputs before $i$. The shifted start is 7. Fix $N=3k+1\ge1000$ and write
$$
 \beta=3/2,\quad X=\beta^N,\quad j=\lfloor .36N\rfloor,\quad r=\lceil .22N\rceil,
 \quad m=N-j,\quad h=m-r,\quad P=3^j,\quad Q=3^m,\quad q=PQ,\quad
 \Delta=P\lfloor X/P\rfloor .
$$
Only the first $j+r\le .58N+1$ input parities are used in constructing the test. Take all length-$N$ binary words $b$ agreeing with these parities, ending in a 1 and containing exactly $k$ zeros. No path restriction is imposed afterwards. Put
$$
 R_b=-2^{-N}\sum_{i=0}^{N-1}b_i2^i3^{N-1-i}\pmod q,\qquad
 C_\chi=\sum_b\big(\overline{\chi(R_b)}-\overline{\chi(R_b+\Delta)}\big).
$$
Both arguments are units since $R_b\equiv1\bmod 3$. Distinct $R_b$ remain distinct modulo $Q$, as the last $m$ bits are read from right to left by reduction modulo 3 and division, and the first $j$ are fixed.

Since $P\mid Q$, $a\mapsto 1+Qa$ identifies the additive group modulo $P$ with the kernel of reduction to units modulo $Q$. Write $e(z)=\exp(2\pi iz)$. For $c\bmod P$ let $\mathcal F_c$ consist of characters modulo $q$ with
$$
 \chi(1+Qa)=e(ca/P).
$$
Each family contains $\varphi(Q)$ characters. Indeed the unit group is cyclic and the extensions of one character are a coset of the characters modulo $Q$. When $3\nmid c$, all are primitive because they are nontrivial on $1+q/3$. Define
$$
 T_c(u)=\frac{\sqrt X}{\varphi(Q)}
 \sum_{\chi\in\mathcal F_c}\chi(u) C_\chi L(1/2,\chi).
$$
Omit the principal term, whose coefficient is zero.

## A uniform gap for every family

Let $I_N$ indicate $E_N=k$ and $x_{N-1}$ odd, and set
$$
 D_N=\sqrt X\big(x_N^{-1/2}-(x_N+\Delta)^{-1/2}\big),
 \qquad \epsilon_N=1.5\cdot 2^{-.0141N}.
$$
Then
$$
 \boxed{\quad |T_c(1)-I_N D_N|\le\epsilon_N\quad\text{for every }c.\quad} \tag{1}
$$
Here $7X<x_N\le8X$ by iteration and $\Delta\ge .99X$ since $\log_2 X-j\log_2 3>.013N$. Hence $D_N\ge .99/(2\cdot9^{3/2})>.0183$ while $\epsilon_N<.0001$.

In particular for each first-failure candidate, **one can choose any one primitive family**, even based on which one admits a good estimate. It suffices to prove $\min_{3\nmid c}\Re T_c(1)<.01$ for every remaining candidate. A first failure gives $\Re T_c(1)>.0182$ in all $\varphi(P)=2^{.57058\ldots N+O(1)}$ such families. Conversely survival implies $I_N=0$. The finite initial check is covered by [the direct calculation](check.py). This is a modified test, with a longer prescribed prefix and a shift divisible by $P$.

## Proof and the shape on the subgroup

At $u=1$ use the convergent character series as in the earlier note. Orthogonality over $\mathcal F_c$ selects positive integers $n\equiv R_b\bmod Q$ and weights each by $e(ca/P)$ where $n/R_b=1+Qa\bmod q$. Since $P\mid\Delta$, the same $a$ works after translating both $n$ and $R_b$ by $\Delta$. This is the point of choosing the step in this way.

Reverse the last $m$ steps by $v\mapsto(2v+b_i)/3$. The congruence makes every step integral and gives an initial suffix value $v$ with
$$
 n=H^m(v),\qquad \beta^m(v-1)<n\le\beta^m v,\qquad v=x_j+2^r z .
$$
The last equality follows from agreement on $r$ suffix bits, by iteration modulo $2^r$. Different word-integer pairs give different $v$ since $v$ fixes all suffix bits and $n$. Because
$$
 2^r/\beta^j\ge 2^{.0094N},\qquad x_j\le8\beta^j,
$$
no $z<0$ permits $n>-\Delta$, and $z\ge0$ gives $n>0$. Thus translation gives no extra lower endpoint term. Upper cutoff errors vanish, leaving terms $e(ca/P)\sqrt X(n^{-1/2}-(n+\Delta)^{-1/2})$.

At $z=0$ the term exists precisely for $I_N=1$. Then $n=x_N$ and $a=0$ because the full word is genuine. By the derivative bound the absolute sum for $z\ge1$ is at most
$$
 \frac12(\beta^j/2^r)^{3/2}\sum_{z\ge1}z^{-3/2}
 <1.5\cdot2^{-.0141N}.
$$
This proves (1) and absolute convergence after the shift.

For the full central sum put $S(u)=P^{-1}\sum_c T_c(u)$. Since $T_c(1+Qa)=e(ca/P)T_c(1)$,
$$
 |S(1+Qa)-I_ND_N\mathbf1_{a=0\bmod P}|\le\epsilon_N .
$$
Thus all nonidentity points of this subgroup have small values **regardless of the answer at 1**. This rules out a proof of this modified test based solely on propagation of a peak within that subgroup. It does not rule out different forms of amplification.

## GRH estimates at the same resolution

Assume survival through the prescribed prefix, as is necessary at a first failure. Then the remaining number of zeros is $k-E_{j+r}\le h/3$. The word count $M$ is at most $2^{H_0h}$ with $H_0=\log_2 3-2/3$, by the binomial bound. This entropy is the one from the proposed critical tilt. For $3\nmid c$, orthogonality within the family and distinctness modulo $Q$ give
$$
 \sum_{\chi\in\mathcal F_c}|C_\chi|^2\le 4\varphi(Q) M.
$$
Apply the GRH bound $\max_{\chi\in\mathcal F_c}|L(1/2,\chi)|\le q^{o(1)}$ and orthogonality in $u$ to obtain
$$
 \boxed{\quad\mathbb E_{u\bmod q}^{\times}|T_c(u)|^2
 \le 4 X M q^{o(1)}/\varphi(Q)
 \le 2^{-.043729\ldots N+o(N)}.\quad}
$$
The exponent before the sign change is $\log_2\beta+.42 H_0-.64\log_2 3$. This works uniformly even if the family is chosen adversarially. It also holds for the mean square across primitive families. Markov's inequality bounds the fraction of twists on which all those families exceed $.01$ by the same exponential rate. This still allows the identity.

There is a deletion consequence. Within each primitive family a single normalized term has absolute value at most
$$
 2\sqrt X M q^{o(1)}/\varphi(Q)
 \le 2^{-.336210\ldots N+o(N)} .
$$
Thus deleting up to $2^{.336N}$ terms per family changes the result by $o(1)$. Even if an arbitrary total of $2^{.906N}$ terms is deleted without respecting families, at least one primitive family loses at most $2^{.336N}$ terms for large $N$. At a first failure its remaining sum still has real part above $.018$. The same conclusion holds for the mean real part over all primitive families by dividing the worst loss by $\varphi(P)$. This calculation controls sparse contributions only.

[Finite checks](check_central_families.py) verify the margins with rational bounds on $\log_2 3$, and compare the separate families computed by character FFT with subgroup inversion using the Hurwitz zeta expansion. The small tests use $N=10,13$, $j=2,3$ and $r=7$ to keep the spacing condition, with positive and negative controls. These numerical tests do not prove GRH or the missing bound on a family at $u=1$.
