# How many digit positions need a second transfer?

This is a conditional obstruction using Dirichlet GRH as in [the three-copy proof](smooth_local.md). The [reported GRH proof](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L140-L196) has not been independently audited here. All logs are binary except in asymptotic estimates where the base does not matter.

## Result

For every sufficiently large horizon $n$ of the shifted orbit of 7, take the last odd input index $J<n$ and the bits $w_i$. Write $M_i=2^i3^{J-i}$. Use either $c=1$ or $c=2$ in
$$
 H=(7-c)3^{J+1}+\sum_{i=0}^J(c+w_i)M_i+c\cdot2^{J+1}=2^nv,
 \qquad 1\le v<8(3/2)^n.
$$
These identities follow from the recurrence and summing the geometric series. Put $d=\lfloor5.4\log n\rfloor$, $q=\lceil (J+1)/d\rceil$. Partition the positions into $q$ blocks of length $d$, except that the first takes the remaining 1 to $d$ positions. Leave the initial term in the first group and the correction in the last. Since $J>.60n$ eventually, $.11n/\log n<q<.186n/\log n$.

In each block after the first transfer $e_iM_i$ one group to the left. The choices are $e_i=0,1$ except that in the first $b=\lfloor.425d\rfloor$ positions one can also use 2. **Fewer than $.142d$ positions per block actually use 2.**

* For $c=2$ all transfers use only the expanded seed copies. All marked copies stay in place.
* For $c=1$ this is the one-copy expansion with an explicit relaxation. At $e_i=2$ the residual digit $1+w_i-e_i$ can be $-1$. The grouped integers are still positive. The strict one-copy rule does not permit these transfers.

For either convention there is a family of such lists of positive integers with spans below $11\log n$ satisfying both properties below.

1. No nonzero homogeneous polynomial of degree at most $\lfloor q^{6.73}\rfloor$ vanishes throughout, even without permutations.
2. On adjoining $-H$ and dividing by the gcd, every list satisfies $H_*>2^{.80n} q! R_*^{1.01}$.

This rules out corresponding higher-abc tests on both enlarged classes. It leaves the [binary test](sparse_masks.md) open.

## Digit arithmetic

Let $S_h(k)$ be the values $\sum_{i<h} e_i 2^i3^{h-1-i}$ for digits $0\le e_i\le k$. At $k=2$ each residue modulo $3^h$ occurs exactly once, by the last differing digit. Furthermore $S_h(2)$ contains every **even** integer in
$$
 [2\cdot3^{h-1},4\cdot3^{h-1}-2^{h+1}] .
$$
Indeed for $2x$ in that interval, represent $x$ modulo $3^{h-1}$ by $y\in S_{h-1}(2)$. Since $0\le y\le2(3^{h-1}-2^{h-1})$, necessarily $x=y$ or $x=y+3^{h-1}$. The new leading digit is 0 or 2 respectively, and the remaining digits represent $y$.

In contrast $S_h(1)$ contains no nonconstant three-term arithmetic progression. Reducing $X+Z=2Y$ modulo 3 forces the three last digits equal, since they belong to the same two residue classes. Subtract their common contribution, divide by 3 and repeat. Thus no interval even along a fixed nonzero arithmetic step of length three is available with binary transfers.

## Good incoming values

Put $m=3^d$, $B=3^b$, $M=3^{d-b}$ and $Q=mM$. Use transfers in local block units of the form
$$
 T=M u+2^b s,\quad u\in S_b(2)\text{ even},\quad
 s\in S_{d-b}(1),\quad 3\nmid s.
$$
There are $V=2^{d-b-1}$ choices for $s$. Require $.75m\le T\le .85m$ and at most $.334 b$ digits equal to 2. Call this set $\mathcal T$. Its members are units at 3 and even. Its size is $\gg BV$ since for each $s$ the interval $.78B\le u\le.82B$ works for large $d$, as $2^b s/m\le(2/3)^b$. Among the $B$ ternary words, at most $B\exp(-2(.334-1/3)^2 b)$ violate the digit cap by Hoeffding's inequality. Representation is unique modulo $m$ by the ternary observation.

For an interior block let $A$ denote its original coefficient in units $2^i3^{J-i-d+1}$ where $i$ is its starting position. Thus $c(m-2^d)\le A\le(c+1)(m-2^d)$. For incoming $T'$ from the right its final coefficient in units $2^i3^{J-i-2d+1}$ is
$$
 C=m(A-T)+2^dT'.
$$
Choose $a=A/m-.81$, so $.1<a<2.3$ eventually, and require $C$ in $[a m^2,(a+.01)m^2]$. For a fixed $T'\in\mathcal T$ and a choice of $s$ the conditions on $C$ are
$$
 C\equiv m(A-2^b s)+2^dT'\pmod Q,\qquad C\equiv A\pmod2 .
$$
The residue modulo $Q$ is a unit. These residues are **distinct across all pairs** $(T',s)$. Reducing modulo $m$ recovers $T'$ in its interval, and then reduction after dividing the difference by $m$ recovers $s$ modulo $M$, hence $s$ itself.

Outside at most $M^2m^{o(1)}$ unit residue classes modulo $Q$, there are at least $B m^{-o(1)}$ distinct such integers of the prescribed parity with all prime factors below $n^{.96}$. To see this, take $l=1$ for odd and $l=2$ for even and draw $l$ times a product of 18 independent uniform primes in $[P,1.0001P]$ with $P=(a m^2/l)^{1/18}$. These integers fit in the interval and have the required parity. As in [the smooth representative estimate](smooth_local.md), the prime number theorem and the GRH bound for nonprincipal character sums over primes give nonprincipal Fourier coefficients at most $m^{-1+o(1)}$ for the product law on units modulo $Q$. The modulus is still polynomial in $n$. Parseval bounds the sum of squared deviations from uniform by $m^{-2+o(1)}$. Classes below half the uniform mass therefore number at most $Q^2 m^{-2+o(1)}=M^2 m^{o(1)}$. Each individual integer has probability at most $m^{-2+o(1)}$ by unique factorization, giving the asserted count. All estimates are uniform in the block.

Call $T'$ good for this block if at least half the $s$ choices yield nonexceptional classes. At most $2M^2 m^{o(1)}/V$ incoming values fail, by pair injectivity. With $\beta=.425$ and $r=(1-\beta)\log_3 2$,
$$
 B=m^{\beta+o(1)},\quad V=m^{r+o(1)},\qquad
 \beta+2r-2(1-\beta)>.0005.
$$
Thus the bad incoming count is $O(BV m^{-.0004})$. This strict comparison is why we can limit the second transfer to the initial 42.5 percent.

## Recursion and conclusion

At fixed good $T'$, each smooth representative determines
$$
 T=A+(2^d T'-C)/m,\qquad u=(T-2^bs)/M .
$$
The congruences make $u$ integral and even. We have $.80\le T/m\le .81+.85(2/3)^d$, so $u/B$ is in $[.78,.82]$ eventually. The interval lemma realizes all these values. Distinct pairs of $s$ and representatives give distinct transfers by the uniqueness modulo $M$ of $s$ and the displayed coefficient equation. Remove the transfers exceeding the cap on digits equal to 2. Their number is at most $BV\exp(-2(.334-1/3)^2 b)$, a fixed power saving. Also remove those bad for the next block to the left, if any. There remain $BV m^{-o(1)}$ choices since both losses have fixed power savings.

Start by choosing the last transfer from $\mathcal T$ good for the penultimate block, then proceed left through block 2. The last block has a positive residual by $T\le.85m$ and its original coefficient at least $m-2^d$. The first group is positive by construction and interior coefficients are positive by the smooth interval. All spans are at most $2d$.

Since $m\ge n^{8.55}$ eventually and $8.55(\beta+r)>6.73$, the number of choices at every stage exceeds $q^{6.73}+1$. For the polynomial claim eliminate the first coordinate on the sum hyperplane. Fixing the suffix, the polynomial in coordinate 2 has more roots than its degree. Iterate on each coefficient through coordinate $q$. Homogeneity extends vanishing on the hyperplane of sum $H\ne0$ to identically zero.

Only the first and last groups require separate radical costs, each $O(\log n)$ after stripping 2 and 3. The gcd has log $O(\log n)$ as well. Indeed it divides the first group, a power of 3 times an integer of size $O(3^{2d})$, and the last, a power of 2 times an integer of size $O(3^d)$. The remaining primes from the positive entries cost at most $n^{.96}\log n=o(n)$ bits. Consequently $\log H_*=n+\log v-O(\log n)$, $\log R_*\le\log v+o(n)$ and $\log(q!)<.186n$, giving the claimed margin.

[Integer checks](check_two_masks.py) verify finite digit and residue cases and the exponent comparisons. They do not test the asymptotic GRH input.
