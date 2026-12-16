# Counting sparse intervals in Antihydra

This is a separate argument using a published quantitative theorem. It bounds the **number** of exceptional intervals, whereas [the Vojta draft](vojta.md) seeks a computable bound on the **location** of the last one. I have not established priority for either result.

Let $x_0=8$, $x_{i+1}=\lfloor 3x_i/2\rfloor$, $a=2/3$, and $d_i=x_i-1$. For $t=2^j$ with $j\ge0$, write $k_t$ for the number of even $x_i$ in $[t,2t)$. I obtain
$$
 \#\{j:k_{2^j}\le k\}\le \exp(C(k+1)^2)
$$
for an absolute effective $C$. Consequently the number $E(N)$ of even terms up to but excluding $N$ satisfies, for sufficiently large $N$,
$$
 E(N)\gg \log N\,\sqrt{\log\log N}.
$$

## Proof

The recurrence gives $7a^{-t}\le d_t\le 8a^{-t}$ and
$$
 3d_t+\sum_{i=1}^{k_t} a^{r_i}=3a^t d_{2t}
$$
where $0\le r_1<\dots<r_{k_t}<t$ are the offsets of even terms. If $k_t=0$ then $2^t\mid d_t$, impossible for $t\ge 8$.

Fix $1\le m=k_t\le k$. Initially use the vector $(d_t,a^{r_1},\ldots,a^{r_m})$. During the argument we combine terms, retaining a positive integer coefficient $c_i$ for each remaining power and an integer coefficient $c_0$ for $d_t$. At depth zero these are $1$ and $3$ respectively. At a node of dimension $h$ the form
$$
 F=c_0 X_0+\sum_{i=1}^{h-1} c_i X_i
$$
at the retained vector is the original left side multiplied by a positive integer $M$, with $c_0=3M$. Each retained exponent is an original offset. Take $S=\{2,3,\infty\}$, use the coordinate forms at 3 and infinity, and replace $X_0$ by $F$ at 2. Write $A_v$ for the $h$-th root of the local absolute determinant. For a vector $X$ let $H$ be its multiplicative projective height. Since the powers are units outside $S$ and $d_t$ is integral,
$$
 d_t\le H=\prod_{v\in S}\|X\|_v\le d_t3^t.
$$
The lower bound follows already from the real ratio to a retained power. At 2 we have $|F(X)|_2\le |c_0|_2 2^{-t}$. By the product formula for each retained power the product of the $3h$ ratios $|L_i^{(v)}(X)|_v/(A_v\|X\|_v)$ is at most
$$
 d_t2^{-t} H^{-h}\le H^{-h-1/10}
$$
for $t\ge32$, using the bounds on $d_t$ and $H$.

We apply [Evertse and Ferretti, Theorem 3.1, pp. 523–524](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=12). For clarity the following binning handles the individual exponents in that theorem. Put $B=\max(3,c_0,\ldots,c_{h-1})$. Normalize the form at 2 to have coefficient 1 on $X_0$, thus determinant 1. The product is unchanged. The new first ratio is at most $2^{-t}/\|X\|_2\le 1$, since a power with exponent less than $t$ is retained. All other ratios are at most 1. The affine coefficient heights are at most $B$.

The negative logs to base $H$ of the ratios are nonnegative and sum to at least $h+1/10$. Round down to multiples of $1/(60h)$, losing at most $1/20$ in total. Reduce some entries further on the same grid by a deterministic rule to obtain sum $h+1/20$. The negatives satisfy (3.4) and (3.5) with $\epsilon=1/20$. There are only $\exp(O(h))$ grids. Indeed at each place the retained powers have monotone log ratios in exponent order, all bounded by an absolute constant since $H\ge 7(3/2)^t$ and the local norms are at most $8\cdot 3^t$. A monotone sequence of length $h-1$ on $O(h)$ levels has at most $2^{O(h)}$ possibilities by stars and bars. For the remaining coordinate at each place one may cap its rounded exponent at $h+1$ before reducing the sum, yielding $O(h^2)$ choices. Theorem 3.1 with $D=1,R=h+1$ now covers the vectors by $\exp(O(h))$ proper subspaces, provided
$$
 H>\max(B^{1/(3(h+1))},h^{20h}).
$$

**Controlling large offsets.** At every node the original powers are partitioned into groups. Retain the smallest exponent in each group, and prescribe the offsets of all other members from that representative. With $U$ the largest such offset, use $M=3^U$ to clear denominators. Thus $B\le (m+3)3^U$ irrespective of the preceding history. Because $U<t$ and $h\ge2$, the displayed height threshold holds whenever $t\ge 1000(m+1)^2$. This avoids any need for an upper bound on the heights of the subspaces.

**Counting indices.** In each subspace take one nonzero vanishing linear form. At the real place the two largest nonzero terms in absolute value are within a factor $h$ of each other. If one involves $d_t$, the quantity $t+r_i$ is confined to an interval of length $O(1+\log h)$ depending on the coefficients, by the two bounds on $d_t$. Since the intervals $[t,2t)$ are disjoint, this accounts for only $O(1+\log h)$ indices for that pair. Otherwise a difference $r_i-r_l$ lies in a list of $O(1+\log h)$ integers depending on the coefficients. For each possibility merge the two corresponding groups, keeping the smaller representative and updating all offsets. Reapply the covering argument to the reduced dimension. There are at most $h^2$ choices of pair. At dimension two any nonempty intersection forces a comparison involving $d_t$. Thus the tree has at most $\prod_{h=2}^{m+1}\exp(O(h))=\exp(O((m+1)^2))$ nodes, including the terminal comparisons. Summing over $m\le k$ and restoring the discarded small indices gives the claimed estimate.

For $J=\lfloor\log_2N\rfloor$, choose $k=\lfloor c\sqrt{\log J}\rfloor$ for a sufficiently small fixed $c>0$. At most $J/2$ of the first $J$ intervals have at most $k$ even terms for large $J$. Summing gives the result.

## Limitation

Non-halting requires $E(N)\ge N/3$ for every $N$. Even an optimal count of the number of sparse dyadic intervals would not by itself exclude a single very late failure. The estimates here are asymptotic, with no claim that they improve the direct simulation at any practical horizon.
