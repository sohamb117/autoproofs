# Which height comes from the logarithmic forms?

This note separates a loss in [the periodic construction](periodic_family.md) from an alternative with a coefficient-independent height. The geometric motivation is [Theorem A of the December Vojta manuscript, lines 239–277](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex), which I have not independently audited. All height calculations, including the counterexample, are elementary. Logs are binary.

## 1. The periodic arrangement loses a linear number of bits

In the periodic construction at a hypothesized first failure of length $n$, let $m=\lfloor n^{.07}\rfloor$, $\ell=\log n$. Remove proportional duplicates among the linear forms defining the boundary. There are $s=O(\ell n^{.995})$ remaining forms, including the form $z$ for the total. Each can be individually scaled to primitive integral coefficients of bit size $O(\ell)$. Indeed each positive form is supported on $O(\ell)$ consecutive positions, so stripping the common powers of 2 and 3 leaves coefficients of polynomial size. The total form $-Hz$ scales to $z$.

At the projective parameter point $P=[1:t_1:\ldots:t_m]$, consider the map with coordinates given by wedges of $m$ logarithmic differentials of ratios of these forms. More precisely, for each ordered basis $I$ of $m+1$ forms take the wedge of the logarithmic differentials of their ratios to the first member. In the common affine differential basis its coefficient up to sign is
$$
 \frac{\det(F_i:i\in I)}{\prod_{i\in I}F_i(P)}.
$$
This follows by evaluating the determinant with first column replaced by the evaluations at $P$, then subtracting multiples of its first row. The ratios are unchanged by individual rescaling. Clearing the common denominator $\prod_{i=1}^s F_i(P)$ gives integral coordinates of log magnitude at most
$$
 O(m\log m+m\ell+s\ell)=o(n).
$$
Here all parameters have $O(\ell)$ bits. At least one basis exists by the linear embedding. Thus the projective height of this specific system of logarithmic sections is $o(n)$ on the whole grid. Yet the primitive original list has log height at least $n-O(\ell)$. A comparison with coefficient one from this wedge height to the list height must lose at least $n-o(n)$ bits. Rational recombinations with system-dependent coefficients can reintroduce that height. This explains why the flexibility in the additive constant and exceptional set of the fixed-system theorem is consequential here.

## 2. Recovering linear intrinsic height using cut blocks

Let $w_i$ be the shifted parity bits from 7. Expand one seed copy through **all** $n$ positions to obtain
$$
 6\cdot3^n+\sum_{i<n}(1+w_i)2^i3^{n-1-i}=2^n(d_n-1).
$$
For a word $W$ of length $l$ put $C(W)=\sum_{i<l}(1+w_i)2^i3^{l-1-i}$. Give each bit cost $a+w_i$ where $a=\log(3/2)$. Read from the left. End a block at the first cost at least $.99\ell$, and cut it internally at the first cost at least $.495\ell$. Discard the incomplete final block. Write $m$ for the number of completed blocks in this construction. Each complete length is $O(\ell)$ and its first part has length $u>.29\ell$ for large $n$. Both part costs are at most $.495\ell+\log 3$.

Set $b=\lfloor.29\ell\rfloor$. For each block decompose its coefficient $C=X+Y$ by taking the first part for $X$, then sending an arbitrary subset of the seed copies in its first $b$ places to $Y$. This is a local split with movement to the right. Thus
$$
 X=3^{l-u}C(W_{[0,u)})-\sum_{i<b}e_i2^i3^{l-1-i},\quad e_i\in\{0,1\}.
$$
Both entries stay positive. There are $2^b$ distinct choices by the first differing bit at 2. Use the point $x=X/C$ on the line with $0,1,\infty$ removed. Its height is $\log(C/\gcd(X,C))$. On the product of $m$ lines the sum of these heights is a natural log canonical height since each three-point boundary changes degree $-2$ to degree one. The corresponding truncated count over the rationals counts primes of all the reduced triples $(X,Y,C)$ jointly, each prime once. Write $R$ for their radical. These coordinates do not need any height comparison with the original list.

**Radical.** For every choice of masks
$$
 \log R=o(n).
$$
For fixed length the number of possible complete words is at most $3n^{.99}$ by the Bernoulli law with probability $1/3$ of a one. This counts $C$. The value $X$ only needs the first part and mask, apart from lengths, giving at most $3n^{.785}$ choices. The analogous assertion for $Y$ uses the second part and the mask without the bits of the first part. Allow $O(\ell^2)$ length pairs and $O(\ell)$ bits per coefficient. Primitive reduction only removes primes.

**Height.** Uniformly over blocks a fraction $1-o(1)$ of their masks have $\log\gcd(X,C)=o(\ell)$. Here are the details. There is no factor 3 in $C$ by its last digit. For $p^k\mid C$, $p\ne3$, specifying $p^k\mid X$ costs probability at most $2^{-s}$, where
$$
 s=\min(b,\lfloor\log_3(p^k)\rfloor).
$$
Fix all bits after the first $s$. Differences after factoring out $3^{l-s}$ are nonzero with magnitude below $3^s$, so the remaining masks inject modulo $p^k$. This includes $p=2$. For $p^k\le\sqrt\ell$ the sum of the log weights $\log p$ is $O(\sqrt\ell\log\ell)$ by counting integers. Above that cutoff every probability is $O(\ell^{-(\log_3 2)/2})$, and all weights together are $O(\ell)$ since they sum to $\log C$. Markov's inequality gives the claim, for instance with threshold $\ell^{.9}$.

Keep such masks independently in every block. Since $3^l-2^l\le C\le2(3^l-2^l)$ and $m=\Theta(n/\ell)$, every point on this product grid has
$$
 \sum_{j=1}^m h(x_j)=(\log 3+o(1))n .
$$
If $E_n=(n-1)/3$, then
$$
 m\log m=\left(\frac{a+1/3}{.99}+o(1)\right)n,\qquad
 \frac{\sum h(x_j)}{m\log m}\longrightarrow
 \frac{.99\log 3}{a+1/3}>1.70
$$
in the sense of uniform size estimates under that digit-count hypothesis. No assertion of infinitely many first failures is needed. In particular the entire grid violates
$$
 \sum h(x_j)\le 1.01\log R+1.70m\log m.\tag{1}
$$
By product interpolation no nonzero polynomial of individual degrees below $(1-o(1))2^b$ vanishes throughout. This gives a sufficient **restricted** exceptional-degree target for these particular normalized block triples at sufficiently large lengths. Indeed each digit block used here has been kept intact in its own sum, so the bound uses the actual binary language. It does not prove the restricted estimate. The finite diagnostics below also show why the height statistic alone, without the radical term, needs care.

## 3. Why the unrestricted product theorem is insufficient

For any fixed $A,c>0$ and sufficiently large $m$, there is a set $\mathcal U$ of more than $m^A$ rational numbers in $(0,1)$ such that **every point of $\mathcal U^m$** satisfies
$$
 \sum h(x_j)> 1.01\log R+c m\log m.
$$
Take $X=\lfloor m^{.9}\rfloor$ and fix an integer $r\ge2$ with $.9r>c$ and $.9(r+1)>A$. Among products of $r$ distinct primes in $(X/2,X]$ there are $N\gg_r (X/\log X)^r$ distinct integers by the prime number theorem. Group them modulo the smallest power of two $Q>X^{r-1}$. Cauchy gives at least $(N^2/Q-N)/2\gg_r X^{r+1}/(\log X)^{2r}$ unordered pairs in common classes.

For each pair $u<v$, the two products are coprime. A common prime could be divided out while retaining the congruence modulo $Q$, leaving two distinct positive integers below $Q$ in the same class. Also $(v-u)/Q<X$. Thus $u/v$ are distinct reduced fractions of height at least $r\log(X/2)$ and all prime divisors of their reduced triples are at most $X$. Hence $\log R\le X\log X=o(m)$ for the entire product grid. This proves the assertion. Restricting the grid to distinct coordinates still forces individual degrees at least $|\mathcal U|-m+1$ by interpolating one variable at a time.

In particular even the choice $r=2$ gives heights $(1.8+o(1))\log m$ per coordinate and more than $m^{2.6}$ choices, defeating the unrestricted analogue of (1). The reported fixed-dimension Vojta theorem allows its exceptional set to depend on dimension and the prescribed constant, consistently with this obstruction.

## Checks

[The checker](check_block_height.py) tests 992 binary words and sample coprime-product constructions. In the surviving prefix at $n=262144$ it finds 15,366 complete blocks. Keeping the best half by height in each block gives a minimum sum of heights divided by $m\log m$ of approximately 1.96518. This is a finite floating-point diagnostic on heights, not a check of (1) or its radical, and the asymptotic estimates have no evaluated onset here.
