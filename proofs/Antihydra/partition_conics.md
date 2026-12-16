# Exponentially many forced higher-abc factors, all avoided by one-copy cuts

This is an elementary consequence of the rational specialization of the [reported sharp higher abc statement](https://math.mit.edu/~drew/abc/index.html), together with a modification of the [sparse mask construction](sparse_masks.md). The arguments proving necessity and avoidance do not assume abc. I have not checked priority or independently audited the external theorem.

## 1. Necessary factors

Let $q\ge3$, $k=q+1$, $x_k=-\sum_{i\le q}x_i$. Write $S_A=\sum_{i\in A}x_i$. For an ordered partition of the $k$ indices into four nonempty blocks $A,B,C,D$ form
$$
 F_{A,B,C,D}=S_B^2-4S_A S_C .
$$
Identify the exchange of $A,C$. Write $\Phi_q$ for the product over these partitions modulo that exchange, always after eliminating $x_k$.

Suppose for fixed $0<\epsilon<1$ a nonzero homogeneous polynomial $P$ in the first $q$ entries and a finite constant $K$ give
$$
 H_*\le K R_*^{1+\epsilon}
$$
for all primitive integer lists with sum zero, no zero entries, and $P\ne0$. Here height is maximum absolute value and radical counts primes of the product once. Then
$$
 \boxed{\Phi_q\mid P,\qquad \deg P\ge 4^k-4\cdot3^k+6\cdot2^k-4.}
$$
Even an arbitrarily large $K$ cannot change this. If one only requires the estimate for $q$ positive entries and the negative total, the factors with $D=\{k\}$ are still necessary, giving degree at least $3^q-3\cdot 2^q+3$.

**Proof.** Fix a partition. For $t=2^L$, prescribe the four block sums
$$
 ((t-1)^2,\ 2(t-1),\ 1,\ -t^2).
$$
Independently split each block sum in fixed positive rational proportions among its indices. Clear a common denominator $b$ of the proportions and divide by the gcd. That gcd divides $b$ by the sum on $C$. Thus $H_*\ge t^2/k$ by the sum on $D$, while $R_*\le c(t-1)$ since only 2, the fixed numerator and denominator primes, and the primes of $t-1$ can occur. The ratio tends to infinity. Hence $P$ vanishes on these lists for all sufficiently large $L$ for each fixed choice of the proportions. By homogeneity the uncleared lists also give zeros.

The evaluation is polynomial in $t$ and in the free proportions (eliminate the last proportion in each block). Infinitely many $t$ force all its coefficients to vanish for every such rational choice, and the open simplices of rational choices are Zariski dense. Varying overall scale by homogeneity now covers the open part of the quadric where the four sums are nonzero. Indeed normalize $S_C=1$ and take $t=1+S_B/2$. The three linear forms $S_A,S_B,S_C$ are independent on the sum hyperplane. The quadratic form has rank three and is irreducible even over the complex numbers. Thus $F_{A,B,C,D}$ divides $P$.

To distinguish factors evaluate on the vectors $e_i-e_j$ in the sum hyperplane. The value is 4 across $A,C$, 1 between $B$ and every other block, and zero otherwise. This recovers $A,C$ as the two sides of a complete bipartite graph, then $B$ by its edges of value 1 to those sides, then $D$. Proportional signatures are equal since both have maximum 4 and all values are nonnegative. Hence the product divides $P$. Counting surjections to four labels and dividing by two counts the factors. Their degree two cancels that division. For the positive restriction fix $D=\{k\}$ and count surjections onto the other three labels.

## 2. Simultaneous avoidance by a single valuation condition

Let $x_1,\ldots,x_q$ be positive integers of total $H$, and append $-H$. Suppose for $j\ge2$ the orders $v_2(x_j)$ are pairwise distinct multiples of four strictly below $v_2(H)$. Then
$$
 \boxed{\Phi_q(x_1,\ldots,x_q)\ne0.}
$$
Indeed every nonempty proper subset of the positive entries has sum of order divisible by four. If it omits the first entry use the unique least order. Otherwise subtract the complementary sum from $H$. The total itself need not have order divisible by four.

Exactly one block has negative sum. If this is $A$ or $C$ the product $S_AS_C$ is negative. If it is $B$, then $|S_B|=S_A+S_C+S_D>2\sqrt{S_AS_C}$. In the remaining case $D$ is negative. The other three sums are proper positive subset sums. In $S_B^2=4S_AS_C$ their orders would give $0\equiv2\pmod4$, impossible. Homogeneous vanishing is unchanged by primitive normalization.

## 3. Preserving the degree and radical budgets

Apply [the sparse transfer proof](sparse_masks.md) to an orbit prefix from 7 with exactly $(n-1)/3$ odd inputs and $\ell=\log_2 n\ge2^{19}$. Use its notation, including $W=.925\ell$, $B=\lfloor.57\ell\rfloor$, $A=\lfloor2^{.06608\ell}\rfloor$. Make the following changes.

* From the right, after each completed cost threshold extend the block on the left until its starting index $i$ is divisible by four. This costs at most three more positions, since position 0 is available. Stop on a possible incomplete remainder as before. Complete block cost is below $W+4\log_2 3$, and lengths are still between $.583\ell$ and $1.6\ell$. The bounds $.35n/\ell<k_{\rm blocks}<.993n/\ell$ persist by the same total cost bounds.
* In every group except the first, send the seed copy at its start $i$ to the left exactly when $w_i=1$. The residual coefficient at $i$ is now 1. Use the next $B$ positions for regular masks, or the next $\lceil2.08\ell\rceil$ positions in the large choice rule. These fit and leave the final position untouched by the lower length bound. For a given suffix the group begins with $M_i=2^i3^{J-i}$ and every other contribution has larger binary order. Thus its order is $i$. Group starts are distinct multiples of four below $n$, while $H=2^nv$ has order at least $n$.
* The two entropy constraints are unchanged since the regular window still has $B$ positions. Count the initial original digit with the remaining ordinary digits outside that window, and allow one extra bit for the incoming forced decision. The log count for fixed length, flag and count of marked positions in the window is bounded by
$$
 W+.074\ell+4\log_2 3+1+3\log_2(eB)<.9992\ell.
$$
Here $e$ is Euler's number. The terminal correction is recorded by the same flag. The extra position of possible incoming material still leaves every span below $11\ell$.
* Within each choice rule the least differing mask position distinguishes values. As before discard any large values colliding with regular ones. The rightmost occupied position is fixed at each suffix, has coefficient 1, 2 or 4, and is later than all positions available to groups still farther left. The initial term exceeds half of $H$. These facts preserve the [weighted interpolation argument](local_groups.md). All subsequent dictionary, rare group, gcd and factorial bounds use unchanged upper bounds.

Consequently for some $q<.993 n/\ell$, **all** the resulting lists avoid $\Phi_q$, and for **every** nonzero homogeneous $Q$ of degree at most $\lfloor q^{2.066}\rfloor$ at least one list avoids $\Phi_q Q$ while satisfying
$$
 H_*>2^{.0009n}q!R_*^{1.01}.
$$
This gives a revised sufficient target allowing exponentially many forced factors for free. One could also allow arbitrary powers of them. What remains unproved is a suitable height bound off the remaining exceptions on these local lists, and coverage of the smaller horizons. The construction does not bound the degree of the quotient in the unrestricted theorem.

[The checker](check_partition_conics.py) distinguishes all factor signatures through eight indices, checks all ordered four-block tests for 64 actual small orbit lists, and reruns the sparse entropy bounds with the increased overhead. These computations supplement the general proofs.
