# A bound for runs and prime divisibility on the same orbit

I use the rational case of [EffectiveSubspace](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/logs/EffectiveSubspace.lean), subject to my translation. [MIT reports that the checks pass](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#EffectiveSubspaceProved). I have not independently audited the formal proof. The argument needs neither GRH nor higher abc. It strengthens the fixed-number run bound in [resonance.md](resonance.md) and does not settle survival.

Write $d_0=7$, $w_s=d_s\bmod2$, $2d_{s+1}=3d_s+w_s$, $a=2/3$, $b=\log_2 3$, $\alpha=b-1$. Logs are binary except for $\ln$. At each maximal run start $s$ put
$$
 q_s=d_s+w_s,\qquad r_s=v_2(q_s),\qquad e_s=s+r_s,\qquad Y_s=a^s q_s.
$$
Then $r_s$ is exactly the run length. For zeros iterate on $d$, for ones on $d+1$. At a switch, $q_{e_s}=3^{r_s}q_s/2^{r_s}+1-2w_s$. Thus $3\nmid q_s$ including $q_0=8$. The change in $Y$ is alternately $-a^{e_s}$ and $+a^{e_s}$, so $7\le Y_s\le8$ and at any two starts $s<u$,
$$
 a^{e_s}/3\le |Y_s-Y_u|\le a^{e_s}. \tag{1}
$$

## Prime statistic

Sample $m\ge2$ starts $s_1<\cdots<s_m=T$. Form a graph on the $m$ values $Y_s$ and an extra vertex 0. If $s_1=0$ we also allow substituting the initial value 7 for $Y_0=8$. In that variant put $r_0=0$ in the estimates only. Indeed $Y_s>7$ at every later start by the initial odd digit and the recurrence. The difference from 7 is at most 1. At each prime $p>3$ separately let $W_p$ be the maximum sum of $v_p(x-y)$ over spanning trees. Equivalently, counting distinct residues of all $m+1$ vertices,
$$
 W_p=\sum_{k\ge1}(m+1-\#\{\text{residues modulo }p^k\}).
$$
Indeed process edges in decreasing order of valuation, retaining those joining different components. At each level this spans every residue class. Multiplying all vertices by $3^T$ preserves the statistic. For any finite prime set $P$ above 3 put $W=\sum_{p\in P} W_p\log p$. The star about zero alone gives $W\ge\sum_s\log (q_s)_P$, where the subscript keeps all powers supported on $P$. One can instead count factors of differences, including alternating sums of run monomials. Each prime can choose its own tree.

## Explicit estimate

For integer $t\ge1$ put
$$
 R=m(m+1)/2,\quad B=2\cdot4^m(m+1)^2,\quad
 G=\lfloor B/b\rfloor+1,
$$
$$
 K=2^{(16(m+R+1))^{3m+70}2^7(t+1)^6(1+\lfloor\log(2(t+1))\rfloor)^7}.
$$
Suppose the list $s_1,\ldots,s_m$ has successive gaps at least $G$ and
$$
 \alpha T/2>K(5+\sum_{p\in P}\log p).
$$
Then
$$
 \boxed{ b\sum_{s<T}r_s+r_T+W
 <\alpha T+3+\frac{bT+3}{t+1}. } \tag{2}
$$
Here and below sums over starts refer to the sample. For a single start the same bound follows from $2^{r_T}(q_T)_P\le q_T\le8a^{-T}$.

**Proof.** Use the vector of the $Y_s$. Its projective logarithmic height $h$ lies between $\alpha T/2$ and $bT+3$. Clearing with $3^T$ gives the upper bound. With the optional substitution understood, the ratio $Y_T/Y_{s_1}$ has 3-adic absolute value $3^{T-s_1}$ and differs from 1 by at most $a^{s_1}/7$. The former gives $h\ge b(T-s_1)$ and the latter gives $h\ge\alpha s_1$ by the reduced denominator, proving the lower bound.

Use the list of all coordinate and pair difference forms. Each tree gives a basis by successive removal of leaves and each form has affine height zero. At 2 and 3 use coordinates, at infinity use consecutive differences and the final coordinate, at primes in $P$ use maximizing trees. All other finite sup norms are at most 1. By (1) the unnormalized product of evaluated forms is at most
$$
 8a^{\sum_{s<T}e_s}\ 2^{-\sum_s e_s}\ 3^{\sum_s s}\ 2^{-W}
 =2^{3+\alpha T-b\sum_{s<T}r_s-r_T-W}.
$$
If (2) failed, dividing by the local sup norms to power $m$ would give at most $2^{-(m+1/(t+1))h}$. The displayed threshold covers the height hypothesis since $(1+\ln 6)/\ln2<5$. The reported theorem then gives a nonzero primitive integer relation with coefficients bounded by $2^B$.

Take the latest start $s$ with nonzero coefficient. There is an earlier one since no coordinate vanishes. Clearing by $3^s$ leaves every earlier term divisible by $3^G$. The last numerator $2^s q_s$ is a unit at 3. Hence the last coefficient is divisible by $3^G>2^B$, impossible. This argument also works with the initial 7.

## Late first failure

Let $T$ start the zero run containing the first failure, $E_T=\sum_{i<T}w_i$. Then the failure time is $3E_T+1$ and $r_T\ge1+3E_T-T$. Thus necessarily
$$
 b\sum_{s<T}r_s+W < bT-3E_T+2+(bT+3)/(t+1). \tag{3}
$$
This is a joint constraint. Every earlier selected run of length at least $G$ automatically meets the required spacing when the other earlier selections are also that long. No condition on the terminal length is needed.

For instance take $t=\lfloor(\ln T)^{1/12}\rfloor$, $m\le\ln\ln T/(24\ln\ln\ln T)$ and $\sum_{p\in P}\log p\le T^{0.99}$. Then $\log K\le(\ln T)^{3/4+o(1)}$ by substitution and $G=(\ln T)^{o(1)}$. The threshold holds eventually. The prime set may include all primes from 5 through $T^{0.98}$ by trivial counting. At $E_T\ge T/2$ the budget on the right of (3) is at most $(0.084963+o(1))T$ bits. In particular the longest $m-1$ earlier runs together occupy at most $(1-1.5/b+o(1))T$ positions, dropping shorter runs at cost at most $mG$. The discarded runs need not be included in the tree.

The unresolved step is a lower bound violating (3) at every prospective crash. With $E_T$ near $T/3$, many short runs and small tree scores remain compatible with (3). Even a large score in a finite example cannot be extrapolated. With 7 included as the first vertex and $T$ the only other start, one may take the edge to 7 and then the edge from 7 to $Y_T$. The second counts the $P$-part of the actual digit sum $2^Tq_T-7\cdot3^T$ (including the endpoint correction if $w_T=1$). The star counts the $P$-part of $q_T$. The maximum tree can use the better comparison separately at each prime. The seed also enters through the height and the bound 8. Any fixed odd seed can be treated with changed constants and an initial adjustment at 3. There is no uniform all-horizon conclusion over multipliers.

[Integer checks](check_run_tree.py) compare both definitions of the tree score and verify the product bound. For the nine starts 1044 through 9130 specified there, primes from 5 through 199 give 228.9633 bits against 45.2532 from the star. At seed 21 the first failure is 4. These are algebra checks only.
