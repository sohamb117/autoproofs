# Exact counts from quadratic characters in growing windows

This reduction uses the [reported moving binary forms theorem](https://raw.githubusercontent.com/openai/math/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L179-L188) only in degree four, and the [reported extended RH](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L224-L245) only in degrees one and two. I take both as hypotheses. The finite rank certificate and the sufficient test for survival are unconditional. No priority claim is made.

## The matrix and the test

Let $d_0=7$, $2d_{i+1}=3d_i+w_i$, $w_i=d_i\bmod2$. Fix a window $t\le i<t+h$ and write $e=\sum w_i$ on the window. Use two lists
$$
 a=(8,12,18,27),\qquad b=1-a=(-7,-11,-17,-26).
$$
Assume $d_t>26$. For $s=a,b$, form three numbers per step
$$
 C_{i,j}(s)=6(d_i+s_j)(d_{i+1}+s_{j+1}),\qquad j=0,1,2.
$$
For each prime $p>3$ avoiding all factors in both lists write a row with entry 0 for a quadratic residue and 1 for a nonresidue. Take ranks over $\mathbb F_2$. Let $R_+,R_-$ denote the ranks for the $a,b$ columns separately and $R$ the joint rank, always with the same primes.

**Unconditional certificate.** For every set of allowed rows,
$$
 R_+\le3e,\qquad R_-\le3(h-e),\qquad R\le3h.
$$
If $R\ge3h-2$ then
$$
 \boxed{e=\lceil R_+/3\rceil=h-\lceil R_-/3\rceil.} \tag{1}
$$
The same formula holds simultaneously for every subinterval with its own submatrix and length. Indeed at a zero step the $a$ columns are zero since $C_{i,j}(a)=9(d_i+a_j)^2$. At a one step the same identity holds for $b$. Removing one step loses at most three dimensions. The total shortfall of the two separate ranks from their upper bounds is at most $3h-R$.

In particular **any** prime rows giving $3\lceil R_+/3\rceil\ge h$ on any suffix exclude first failure at its endpoint. This does not require the joint certificate. A first failure must have strictly negative balance change on every suffix. For a prefix partition, one can also sum the lower bounds $\lceil R_+/3\rceil$ on the pieces and add any directly known initial count.

**Conditional theorem.** Let $T$ be large, $H=\lfloor\sqrt T/6\rfloor$. Take $3H+\lceil 10\log_2 T\rceil$ independent prime rows with probabilities proportional to $\ln p$ on $(T^6,2T^6]$, prior to any exclusions. With probability $1-O(T^{-7/2})$ all rows are allowed and (1) holds by the joint certificate for **all** windows starting in $[T,2T]$ of lengths $1\le h\le H$. One list suffices throughout. The onset is unspecified. The use of a matrix avoids requiring every pattern of order $\sqrt T$ quadratic signs to occur at a single prime.

## 1. The chains of linear forms

For $0\le i\le h$ put $D_i=2^i d_{t+i}-3^i d_t$, with $0\le D_i<3^i$. Attach to each vertex $(i,s_j)$ the form
$$
 L_{i,j,s}(X,Y)=3^i X+(D_i+2^i s_j)Y.
$$
It takes value $2^i(d_{t+i}+s_j)$ at $(d_t,1)$. Arrange vertices for a given list along disjoint paths $(i,s_j)\to(i+1,s_{j+1})$. Call an edge inactive when the square identity above holds by the specified bit, and otherwise active. There are exactly $3h$ active edges.

Two forms have the same root precisely when their vertices are linked by inactive edges. Indeed after $k$ steps an offset $r$ must become
$$
 r'=(3/2)^k r-2^{-k}\sum_{u<k}2^u3^{k-1-u}w_{t+i+u}.
$$
Positive offsets stay positive and negative ones negative. For $a_j$ with $j+k\le3$ the upper endpoint is $a_{j+k}$ and the loss is at most $(3/2)^k-1<3$, less than the spacing to the preceding offset. Equality requires all zero bits. For $j+k>3$, the lower bound $1+(3/2)^k(a_j-1)$ exceeds 27. Reflecting offset $r\mapsto1-r$ complements the bits, giving the other list. Same-time offsets are distinct.

Contract inactive edges. The remaining graph is a forest with distinct roots for its vertices. Take one integer $V=d_{t+i}+s_j$ per contracted vertex. Representatives differ within a class only by powers of $3/2$. For every active edge its square class outside 2 and 3 is the sum of the two endpoint classes, in additive notation for square classes.

## 2. At most two vertices can lack a private odd valuation

A private prime at $V$ is a prime above 3 with odd valuation at $V$ and zero valuation at every other chosen representative. Write $A=\ln(3/2)$ and $B=\ln 3$. Thus $\ln V=At+O(h+1)$ uniformly. Two distinct representatives separated by $k$ steps have gcd at most $55\cdot3^k$. Indeed the nonzero difference after multiplying the later by $2^k$ and the earlier by $3^k$ has at most this magnitude, including $k=0$.

For fixed $V$ the sum of distances to all representatives is bounded by $8\sum_{u=0}^h|i-u|\le4h(h+1)$. Hence at a vertex lacking a private prime,
$$
 \ln\operatorname{sf}(V)\le 4Bh^2+O(h+1)
$$
where $\operatorname{sf}$ is the squarefree part. This counts 2 and 3 separately at bounded cost and uses one gcd for each other representative. Since $\operatorname{rad}(V)\le\sqrt{V\operatorname{sf}(V)}$, three such vertices would have
$$
 \ln\operatorname{rad}(V_1 V_2 V_3)
 \le (3A/2+B/6)t+O(\sqrt t)
$$
using $h^2\le t/36$.

Apply moving binary forms to $Y L_1 L_2 L_3$, with the three corresponding forms and $\eta=1/100$. Its four roots are distinct, its projective height is $O(h+1)$ in logarithmic units, and primitive normalization can only remove primes from $2V_1V_2V_3$. Thus
$$
 1.99 At\le \ln\operatorname{rad}(V_1V_2V_3)+O(\sqrt t).
$$
This contradicts $.49\ln(3/2)>\ln(3)/6$ for sufficiently large $t$. This use of fixed degree is uniform over all choices of the three vertices.

The vertex map to square classes outside 2 and 3 therefore has kernel of dimension at most two, by testing the private coordinates. The incidence map from edges to vertices is injective over $\mathbb F_2$ since a nonempty subforest has a leaf. Composing the two maps proves that the rational square classes of the columns have dimension between $3h-2$ and $3h$. Forgetting 2 and 3 could only lower that dimension.

## 3. Reading an entire dyadic range with one prime list

Set $X=T^6$. For any nonsquare product $M$ of a subset of columns in a window of length at most $H$, $\ln(4M)=O(T^{3/2})$. Under extended RH the weighted mean of $(M/p)$ on $(X,2X]$ is
$$
 O(T^{3/2}\ln T/\sqrt X)=O(T^{-3/2}\ln T).
$$
For details apply [Grenié and Molteni, Corollary 1.2](https://sites.unimi.it/molteni/research/papers-pdf/33-molteni-Explicit_versions_of_the_prime_ideal_theorem_for_Dedekind_zeta_functions_under_GRH.pdf#page=2) as in [the gap sieve, section 2](gap_sieve.md) to $z^2-M$ and $z$. The field log discriminant is at most $\ln(4M)$. Removing prime powers costs $O(\sqrt X\ln X)$ and bad primes cost $O(\ln(4M))$. Total weight is asymptotic to $X$.

One row is forbidden anywhere in the entire range with probability $O(T^2/X)$, since there are $O(T)$ integers of log size $O(T)$.
Thus the probability any row is forbidden is $O(T^{-7/2})$. Conditional on all rows being allowed the draws remain independent and each displayed character estimate changes by at most $O(T^{-4})$.

Fix a window of length $H$. Choose a basis of its column square classes before drawing any primes. There are at most $2^{3H}-1$ nonempty basis products, all nonsquare. A given such product has symbol $+1$ on every row with probability at most
$$
 (1/2+O(T^{-3/2}\ln T))^{3H+\lceil10\log_2 T\rceil}
 \le (1+o(1))2^{-3H}T^{-10}.
$$
Union over the products and $O(T)$ windows costs $O(T^{-9})$. Thus the sampled rank equals the square-class rank on every full window outside these exceptions. Shorter windows follow by deletion. This proves the claim.

## 4. Finite verification and the remaining inequality

Run [check_window_rank.py](check_window_rank.py) with Python 3.9 or later. The program uses the first 392 allowed primes above one million for each full window separately. It calculates the Legendre symbols by modular powers and the ranks by integer XOR elimination. It also checks the formulas against direct counts on all 7,260 nonempty subintervals of each window. These smaller primes are chosen for a deterministic certificate, outside the sampling theorem.

| Endpoint | Length | $R_+$ | $R_-$ | Joint rank | Recovered odd count | Last prime |
|---:|---:|---:|---:|---:|---:|---:|
|1,000,000|120|183|177|360|61|1,005,269|
|1,005,061|120|153|207|360|51|1,005,287|

At the second endpoint the first positive-list certificate of a nonnegative suffix occurs at length 60, agreeing with [the earlier obstruction](suffix_windows.md). Each joint rank achieves its maximum, providing a finite check independent of both analytic hypotheses.

The missing inequality is directional. A rank near $3h$ controls the combined lists even on a badly biased word. Survival would follow if every sufficiently late candidate had a suffix with $3\lceil R_+/3\rceil\ge h$ and earlier candidates were checked. This is a sufficient test and could fail at a surviving horizon if suffixes are restricted to short windows. Neither the square-class independence argument nor the GRH sampling estimate proves the required lower bound on the positive list alone.
