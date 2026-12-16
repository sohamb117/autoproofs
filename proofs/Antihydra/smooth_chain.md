# GRH and higher abc on the same seed-seven tuples

Research argument for review, conditional on Dirichlet GRH as [reported by OpenAI](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). I have not audited the external proof. This is an obstruction to a quantitative use of [SharpHigherABC](https://math.mit.edu/~drew/abc/index.html), not a counterexample to its stated quantifiers.

## Main result

Use the actual shifted orbit $d_0=7$, $2d_{i+1}=3d_i+w_i$, $w_i=d_i\bmod 2$. At **every** sufficiently large horizon $n$, write $J$ for the last one before $n$ and
$$
 H=7\cdot3^{J+1}+\sum_{j=0}^J w_j D_j=2^n v,\qquad
 D_j=2^j3^{J-j}.
$$
This follows on multiplying by $3^{n-1-J}$, and $1\le v<8(3/2)^n$. In particular $J> .6n$ for large $n$ since $H<8\cdot3^{J+1}$. No digit-density hypothesis enters.

There are absolute $c,\eta>0$ with the following property. Partition $[0,J]$ into consecutive nonempty blocks of lengths at most $c\sqrt n$, each except the last at least 6. Use the seed as a separate entry and one entry per block, $q$ entries in all. Move a fraction in $[1/8,1/4]$ of the monomial at each block start from the preceding entry into that block, exactly as in [the chain construction](chain.md). Here the common denominator is enlarged to $B=2^{\lceil n/1000\rceil}$. There is a family of such lists satisfying both conditions below.

1. No nonzero homogeneous polynomial of degree below $2^{\eta n/\log n}$ vanishes on all the lists. Permutations are unnecessary.
2. Appending the negative sum and taking primitive integer representatives gives positive summands and
$$
 H_*>2^{.98n} R_*^{1.01}.
$$
Here and below logs are binary except for $\ln$. The radical is that of the product of all entries. There are no vanishing proper subsums.

Consequently choose $q-1=\lceil 2\sqrt n/c\rceil$ blocks as equal as possible. Then $q=\Theta(\sqrt n)$, and the height ratio beats $2^{.97n}q!$ for large $n$. In terms of the checked higher abc statement, if the exceptional degree is $2^{o(q^2/\log q)}$, the multiplicative height constant cannot be $2^{o(q^2)}$ at exponent 1.01, even on this family. In fact the construction applies for every large $q$ by setting $n=\lfloor c^2(q-1)^2/4\rfloor$ and using $q-1$ equalized blocks. It also works at the critical digit-cost cuts of [chain.md](chain.md), regardless of the parity count, with the larger denominator and suffix-dependent choices specified here.

## 1. Smooth numbers in a prescribed interval and residue

Put $X=n/1000$. For all sufficiently small absolute $c>0$, any $m=3^h$ with $1\le h\le c\sqrt n+2$, any unit $a$ modulo $m$, and any $2^{.0009n}\le Y\le2^{.002n}$, there are at least $2^{\eta n/\log n}$ distinct odd integers in
$$
 [Y,1.01Y],\qquad z\equiv a\pmod m
$$
whose prime divisors are at most $X$ and different from 3.

Here are analytic details. Draw a prime $p$ with the log-triangle law of [the explicit formula calculation](shifted_pairs.md), replacing its $X$ by the present $X$. In particular the support is $(X/64,X)$ and the largest single probability is at most $1000\ln X/X$ for large $X$. For any nonprincipal character modulo $m$ and real $t$,
$$
 |\mathbb E\chi(p)p^{it}|\ll (\ln m+\ln(2+|t|)+(\ln X)^2)/\sqrt X. \tag{1}
$$
To verify the twist, multiply the triangle in log coordinates by $e^{itu}$ in the [explicit formula](https://academic.oup.com/qjmath/article/73/2/539/6378791). Each GRH zero contributes at most $16/(9/4+(\gamma+t)^2)$. The real part of the completed logarithmic derivative at $2-it$ gives their summed bound $O(\ln m+\ln(2+|t|))$ by Stirling's estimate and absolute convergence of the Euler product there. The trivial zeros and prime powers have the same absolute bounds as without the twist. The inducing primitive character agrees on this prime support. Dividing by the total weight $\gg\sqrt X$ proves (1).

Take $c$ sufficiently small so (1) is at most $1/2$ for $|t|\le T=\exp(10c\sqrt n)$ and the stated moduli. Thus $m/T$ is exponentially small in $\sqrt n$.

Let $P$ be a product of $r=\lfloor10^{-9} n/\log n\rfloor$ independent draws. There is a tent $g(u)=\max(1-|u-u_0|/.001,0)$ with $\mathbb E g(\ln P)\gg1/r$ by covering the log support of length $r\ln64$ by intervals of width .001 and centering on one of maximum mass. For each nonprincipal character,
$$
 |\mathbb E\chi(P)g(\ln P)|\ll 2^{-r}+1/T
$$
by Fourier inversion, since the Fourier transform of the tent is $O((1+t^2)^{-1})$ and independence raises (1) to the $r$th power. Orthogonality now gives $\mathbb E[1_{P\equiv b\bmod m}g(\ln P)]\gg1/(rm)$ uniformly in every unit $b$. Indeed $rm(2^{-r}+1/T)=o(1)$.

Each integer product has probability at most $r!(1000\ln X/X)^r\le 2^{-r}$ by unique factorization and the choice of $r$. Thus each unit class contains $\gg 2^r/(rm)$ distinct products in this one log interval. Finally multiply by a common $5^i7^j$ with $i,j\ge0$ to place the entire interval in $[Y,1.01Y]$. Such a multiplier exists because $\ln5/\ln7$ is irrational, so a finite initial segment of its nonnegative multiples gives a .001-net modulo $\ln7$ in log units. Choose $i$ from that segment and then $j$ by rounding toward the desired log center. The required displacement tends to infinity since $\ln P\le r\ln X$. Use $b=a(5^i7^j)^{-1}\bmod m$. This proves the assertion, for example with $\eta=10^{-10}$.

## 2. Applying the lemma from right to left

Let the starts be $s_1=0,\ldots,s_{q-1}$ and $s_q=J+1$. Transfer $t_iD_{s_i}/B$ at edge $i$, choosing $B/8\le t_i\le B/4$ with $t_i$ odd and prime to 3. Set $t_q=0$. The last $t_{q-1}$ is free within these restrictions, except that if the final block has length one require $t_{q-1}\equiv B\pmod3$. For any earlier block fix its suffix and write $d=s_{i+1}-s_i$. After clearing $B$, the block contributes $2^{s_i}3^{J-s_{i+1}} C$, where
$$
 S=\sum_{j=0}^{d-1} w_{s_i+j}2^j3^{d-j},\quad
 C=B S+3^d t_i-2^d t_{i+1}.
$$
As $t_i$ varies continuously in the given interval, $C$ ranges from $Y$ to $Y+B3^d/8$. Since $0\le S/3^d<3$ and $d\ge6$, we have
$$
 .1B3^d<Y<3.125B3^d.
$$
Hence this range contains $[Y,1.01Y]$ and $Y$ satisfies the size hypotheses for large $n$. Apply the lemma to
$$
 z\equiv BS-2^d t_{i+1}+3^d\pmod{3^{d+1}}.
$$
This is a unit because $3\mid S$ and $3\nmid t_{i+1}$. Taking $C=z$ gives an integral $t_i\equiv1\pmod3$ in range. It is odd since $B$ is even and $z$ odd. Thus every suffix has at least $2^{\eta n/\log n}$ distinct continuations at this step, and the last edge has more than that many choices too. Every block before the final one now has only small prime factors apart from the displayed powers of 2 and 3.

## 3. Height, radical and interpolation

The cleared seed entry is $(21B-t_1)3^J$, positive and odd. The last block is positive and not divisible by 3, since its last digit is 1, and if the length is one we chose $B+t_{q-1}\not\equiv0\pmod3$. Hence the common gcd is at most $21B$. We have
$$
 \log H_*\ge n+\log v-\log21.
$$
All entries in the interior together contribute at most $\vartheta(X)/\ln2\le 3X/\ln2$ bits to the log radical, using the elementary bound in [shifted_pairs.md](shifted_pairs.md). The seed apart from powers of 3 costs at most $\log(21B)$, the final block apart from powers of 2 costs at most $\log(4B)+c\sqrt n\log3$, and the negative sum apart from powers of 2 costs at most $\log v$. Thus
$$
 \log R_*\le\log v+.007n
$$
eventually. Since $\log v<.585n+3$, we get $\log H_*-1.01\log R_*>.98n$.

For interpolation no symmetry is needed. Parametrize the hyperplane of fixed total by the $q-1$ transfer amounts. The affine map is invertible there by successively reading prefix sums. A homogeneous nonzero polynomial stays nonzero on this hyperplane since the total is nonzero. In transfer coordinates its degree does not increase. If it vanished on every list, fix every edge except the first. The polynomial in the first variable has more roots than its degree, so all its coefficients vanish for every allowed suffix. Repeat with the second variable on these coefficients and continue to a contradiction. Primitive scaling preserves homogeneous vanishing.

## Scope

The proof keeps the seed, diagonal monomials, binary digits and terminal divisibility. The new freedoms are the large denominator, the menu of transfers chosen conditional on later transfers and the use of units modulo 3 instead of multiples of 3. In particular it does not refute an estimate requiring the specific small menus of [chain.md](chain.md) or indivisible binary groups. It shows why improving the escape degree by freely refining the rational splits can lose the distinction between one-third odd density and every other density. The analytic lemma and all large-$n$ quantifiers are asymptotic. [Finite tests](check_smooth_chain.py) check the algebra separately.

## 4. Polynomial denominators and the previous multiple-of-three convention

For any fixed positive integer $A$, take $B=2^{\lceil(A+9)\log n\rceil}$ and restrict block lengths to $2\log n$ or less (retaining the lower bound 6 except at the end). We may require **all** $t_i\equiv3\pmod6$, as in the earlier chain argument. The same height margin holds and the family escapes every degree through $n^A$. This does not require exponentially fine transfers.

First use the analytic argument of section 1 with $r=A+6$, $T=n^6$, and $m\le 3n^{2\log3}$. Now (1) is $O(n^{-1/2}(\ln n)^2)$ and the nonprincipal expectation with the tent is $O_A(n^{-r/2}(\ln n)^{2r}+n^{-6})=o(1/m)$, since $r\ge7$ and $2\log3<3.17$. Every unit class thus has mass $\gg_A 1/m$. The probability of any product is $O_A((\ln n/n)^r)$, so more than $n^A$ distinct products occur per class. The same scaling by 5 and 7 works whenever $Y\ge n^{A+8}$, since $P\le n^{A+6}$.

To maintain the multiple-of-three convention set $t_i=3u_i$, with $u_i$ odd. For every edge $i$ after the first, choose a residue for $u_i$ modulo 3 in advance so that
$$
 BS_{i-1}/3-2^{d_{i-1}}u_i\not\equiv0\pmod3,
$$
where $S_{i-1}$ and $d_{i-1}$ are the word sum and length of the preceding block in section 2. Only one residue is forbidden. Write $b_i$ for the chosen residue and take $b_1=1$. The last edge has more than $n^A$ choices obeying its residue and size conditions. Working backwards on an earlier block, apply the new smooth-number estimate to $C/3$ in the class
$$
 BS/3-2^du_{i+1}+3^db_i\pmod{3^{d+1}}.
$$
It is a unit by construction. The lower endpoint of the interval for $C/3$ is at least $.1B3^{d-1}> n^{A+8}$. Each resulting odd value gives $u_i$ odd in the required residue and size range. The last block is prime to 3 even when its length is one. All other height and interpolation steps apply unchanged.

Thus even allowing an arbitrarily high fixed polynomial degree bound for the exceptional locus cannot save the proposed height test uniformly over polynomial denominators of unrestricted exponent at the indicated block lengths. A **fixed** small exponent or a fixed finite menu of fractions remains outside this conclusion.

In particular a first failure at the critical cost cuts would have $q\le.978n/\log n$ and hence $\log(q!)\le.978n$. The new margin exceeds that factorial budget. The construction also applies to equal-width cuts of length $\lfloor1.1\log n\rfloor$ (with a possible shorter last block), for which $\log(q!)<.92n$ eventually on **every** trajectory from seven, irrespective of the parity count.

### What the finite verifier covers

The small test uses $B=32768$ and an illustrative smoothness cutoff of 500, unrelated to the asymptotic $n/1000$. At cutoff 200 a five-edge example lacked four children for a selected suffix. Raising the cutoff to 500 allowed all four branches at every tested node. The script checks 1,280 lists over five partitions, including a singleton final block, and the full degree-three homogeneous evaluation rank modulo 1,000,003 for each partition. A separate loop tests the residue rule of section 4 on all 960 binary blocks of lengths six through nine. None of these computations verifies GRH or the large-$n$ bound.
