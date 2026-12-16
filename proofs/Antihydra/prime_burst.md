# Large new primes forced by four-term grouping

A conditional obstruction on the actual shifted orbit from 7. The analytic input is [moving binary forms, lines 179–188 of the OpenAI abc manuscript](https://raw.githubusercontent.com/openai/math/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex). The additional uniform claim uses the [reported minimal four-term result, lines 294–321](https://math.mit.edu/~drew/abc/logs/MinimalFourTermException.lean). I have not independently verified those proofs. All logs below are binary.

## Statement

Fix $0<\theta<1/2$. At **every sufficiently large** horizon $n$, use the exact [one-copy expansion](sparse_masks.md)
$$
 H=6\cdot3^{J+1}+\sum_{i=0}^J(1+w_i)2^i3^{J-i}+2^{J+1}=2^n v,
 \quad 1\le v<8(3/2)^n.
$$
Here $J$ is the last odd input position and $J>.60n$ eventually by $H<8\cdot3^{J+1}$. One can select at least $2^{n^\theta/4}$ lists of positive integer groups summing to the same $H$. Each group spans at most $11\log n$ positions and each seed digit moves at most one group left. For each list take a four-block compression $(A,B,Y,-H)$ with $A$ the first group and $B$ the sum of alternate groups from a short initial segment. There are primes with the following simultaneous properties for each $Y$.

* They exceed $2^{n^\theta}$ and occur to exponent one in $Y$.
* They divide no original group in **any** selected list, do not divide $H$, and divide none of the other three entries or any entry of any other selected compression.
* Their product has log at least $\log H-o(n)$, simultaneously for all selected lists. Equivalently one may demand $\log H-\delta n$ for any fixed $\delta>0$ and all sufficiently large $n$.

Thus the $Y$ are independent modulo squares even after adjoining all original entries. Primitive normalization of a compression cannot remove these primes. This statement alone requires no odd-count assumption.

At a putative first failure the same selection can be made inside a modified [four-sum construction](four_sums.md) satisfying its height, four-block avoidance and interpolation budgets. The selection with private primes is a subfamily. The interpolation claim concerns the full family. In this version **every** permitted mask in the construction, even before selection, has
$$
 \log\operatorname{rad}(Y)\ge n-o(n).
$$
This last assertion refers to the indicated partition, not to every possible partition. The growth of the radical is therefore a necessary feature of this way of grouping the entries.

## 1. The adjustable prefix

Set $\ell=\log n$. Use a prefix of $r=(1+o(1))n/\ell$ positions, ending at a block boundary. The first group takes the initial term and a possible remainder of length below $(3+o(1))\ell$. The subsequent prefix groups have length $(3+o(1))\ell$. Fix the first $t=O(\sqrt\ell\log\ell)$ transfer decisions in each such group and leave its last position untouched. The other transfers are independent fair bits. Each bit moves the one seed copy to the preceding group when set. For the unrestricted statement use $t=0$, lengths $\lceil3\ell\rceil$ with a remainder on the left, and ordinary consecutive suffix groups of length at most $\lceil3\ell\rceil$ without transfers. In general any suffix decisions are fixed before this experiment. Only $O(\ell)$ positions immediately beyond $r$ may contribute to the prefix.

Number the groups starting at 1. Let $A$ be group 1, $B$ the sum of the other odd-numbered prefix groups, and $Y$ the sum of all remaining groups. Every free bit changes $A+B$ by exactly $\pm 2^i3^{J-i}$ with the sign fixed by its group. Let $R=r+O(\ell)$ cover all prefix support including incoming transfers. Then $A+B=3^{J-R} a$ for a positive integer $a$ of log $O(r)$, and $Y=H-3^{J-R}a$. Distinct masks give distinct $a$ by the first differing position at 2. Also $3\nmid H$ by the terminal coefficient 4. Original groups have the form $2^u3^v C$ with $\log C=O(\ell)$ by the geometric sum bound, uniformly over choices.

## 2. Almost full radical for most masks

For any fixed $\delta>0$ at most $O_\delta(1)$ masks have
$$
 \log\operatorname{rad}(Y)<\log H-\delta n .
$$
Indeed take $s$ distinct exceptions, for a fixed integer $s>4/\delta+3$, and apply moving binary forms over the rationals with error parameter $1/2$ to
$$
 P=(H:3^{J-R}),\qquad F(X,Z)=Z\prod_{j=1}^s (X-a_j Z).
$$
The point is primitive, of log height $\log H$, and $F$ is squarefree, of log height $O_s(r)=o(n)$. Its truncated count is at most $\log 3+\sum_j\log\operatorname{rad}(Y_j)$ because $F$ is primitive. Thus $(s-1.5)\log H\le s(\log H-\delta n)+o(n)$, impossible since $\log H<1.585n+3$. This fixed-degree argument is uniform in the chosen masks and fixed suffix. For a positive integer $Y$ the log product of primes occurring exactly once is at least $2\log\operatorname{rad}(Y)-\log Y$. Therefore outside these exceptions it is at least $\log H-2\delta n$.

## 3. Controlling primes up to the threshold

Put $Z=2^{n^\theta}$. For every prime $5\le p\le Z$ the law of $Y$ modulo $p$ has point probabilities at most
$$
 1/p+\exp(-n^{1-\theta-o(1)}).
$$
To see this, at frequency $h\not\equiv0\pmod p$, its Fourier magnitude is a product of $|\cos(\pi x_i)|$ over the free positions, where $x_i$ is the centered representative modulo 1 of $h2^i3^{J-i}/p$. Consecutive free positions are at distance at most $g=t+2$. If both endpoints $i,i+b$ of such a gap have $|x|<1/(4\cdot3^g)$, then
$$
 3^b x_{i+b}-2^b x_i=0
$$
because it is an integer of magnitude below one. In a run of such small free phases of total span $s$, the nonzero integer $p x_i$ at its first point is divisible by $3^s$ and has absolute value below $p$. Hence $s<\log_3 p$. Every segment of length $\lceil\log p\rceil+2g+2$ in the region of complete prefix groups therefore contains a free phase above or equal to the threshold. There are $n^{1-\theta-o(1)}$ disjoint such segments or more. Each contributes a factor at most $\exp(-c\,3^{-2g})$ for an absolute $c>0$, by the cosine bound. Since $g=o(\ell)$, Fourier inversion gives the stated error.

The expected log product of primes at most $Z$ dividing $Y$ is $o(n)$. Indeed summing $\log p/p$ even over all integers up to $Z$ costs $O(n^{2\theta})$, and the total error is $o(1)$ since $1-\theta>\theta$. Include 2 and 3 separately. Markov's inequality suffices to remove a fraction $o(1)$ of masks for any fixed allowed loss $\delta n$.

## 4. Simultaneous selection

For $p>Z$ fix every bit outside an interval of $f=\lfloor\log_3 Z\rfloor$ consecutive positions within the complete prefix groups. Inside are $(1-o(1))f$ free positions. The differences of their signed subset sums after factoring out a common power of 2 and 3 are nonzero by the first differing position and have magnitude at most $3^f-2^f<p$. Thus
$$
 \max_y\Pr(Y\equiv y\pmod p)\le 2^{-(1-o(1))f}\le 2^{-.60 n^\theta}.
$$
Select $\lceil2^{n^\theta/4}\rceil$ independent masks conditioned on passing sections 2 and 3, an event of probability $1-o(1)$ for fixed $\delta$. For any ordered pair of samples, fix the second. Its compression has $O(n)$ prime divisors. The chance that a prime above $Z$ from this set divides the first $Y$ is at most $O(n)2^{-.60 n^\theta}$ by conditioning. A union bound over pairs tends to zero. The primes common to $Y$ and $H$ have log product $O(r)$ since they divide $a$ apart from 3. For $A,B$ the same bound holds for **all** their primes other than 3 by their support. No original positive group has a prime above $Z$ outside 2 and 3. This proves the selection, with log loss $3\delta n+O(r)$, and diagonalization over fixed $\delta$ gives the stated form.

## 5. Compatibility with the first-failure budget

Use the complete blocks from section 4 of [four_sums.md](four_sums.md), retaining only the suffix starting at the first such boundary $r\ge n/\ell$. The overshoot is $O(\ell)$. The prefix width for all but its first group is $M\lceil3\ell/M\rceil$ with $M=o(\ell)$ from that proof. All starts except possibly that of the first group thus have the prescribed residue. Set the first $t$ transfers by its unit rule, and leave the last digit untouched. The binary orders and all four-block avoidance conclusions persist.

For clarity, write $p_0$ for the number of prefix groups including the initial one and $k$ for the number of retained complete blocks. Put $k'=k+p_0$. We have $k'<.993n/\ell$ eventually because $p_0=O(n/\ell^2)$ and $.9183/.925<.993$. With $A_0=\lfloor2^{.06608\ell}\rfloor$ use $R_0=\lceil\sqrt{2(k')^{2.066}/A_0}\rceil=o(n/\ell)$, $q=k'-12R_0$. Apply the [regular and rare rules](sparse_masks.md) to the $k$ suffix blocks, making $k-15R_0$ decisions followed by $3R_0$ large groups. The same budget $\sum j r_j\le\lfloor q^{2.066}\rfloor$ bounds the expensive decisions by $R_0$. Each prefix group except the first has more than $2^{(3-o(1))\ell}-1$ distinct choices, enough for every allowed index, and all these choices are permitted. The last occupied digit fixes the 3-adic order for the weighted interpolation proof as before. Prefix spans are at most $(6+o(1))\ell$ including incoming digits. The additional individually charged coefficients cost $O(p_0\ell)=o(n)$. In fact all exceptional group and dictionary charges together are now $o(n)$, so the previous margin $(1-.00585-.993-o(1))n>.0009n$ persists.

Finally apply the four-term estimate from [the avoidance argument](four_sums.md) to $(A,B,Y,-H)$ for any fixed exponent $c>1$. The gcd has log $O(r)$ because it divides $A$ and $H$, and $3\nmid H$. The resulting inequality gives
$$
 \log H-O(r)\le c\big(\log v+\log\operatorname{rad}(Y)+O(r)\big)+O_c(1).
$$
Letting fixed $c$ approach 1 yields the uniform lower bound $n-o(n)$. Consequently a compression strategy that needs these new primes to have sublinear log mass is incompatible with the reported estimates. This does not exclude other methods of combining four-term bounds.

[Finite checks](check_prime_burst.py) test the free-phase threshold, the transfer identities and the large-prime injectivity argument. They do not test the moving theorem or provide an onset.
