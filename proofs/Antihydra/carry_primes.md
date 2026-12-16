# A degree-eleven GRH test for Antihydra

This is a conditional reduction with an unconditional finite test. The infinite upper bound for seed seven remains open. No priority claim is intended.

Take $T(x)=\lceil 3x/2\rceil$, $x_0=7$, $w_i=x_i\bmod 2$ and $E_n=\sum_{i<n}w_i$. The target is $3E_n\ge n$ for every $n$. Put
$$
 \beta=3/2,\qquad g=3^{2/3}/2=1.04004\ldots.
$$

## A test on the actual orbit

Start a second coordinate $y=0$ of mass one. At each step follow all integral transitions
$$
 (x,y)\mapsto ((3x+b)/2,(3y+c)/2).
$$
Here $b\in\{0,1\}$. For $b=1$ allow only $c=0$. For $b=0$ allow $-2\le c\le 2$ integral. The weight is $1-|c|/3$. Add masses at coincident states. Use $C_w(y)$ for the terminal mass and $Z(w)$ for its sum. One may reset the second coordinate at any position to study a suffix.

Fix $N\ge10^6$, $X=N^{10}$ and primes $X<p\le 2X$ with $p\equiv1\pmod {11}$, weighted by $\log p$. For a suffix $w$ of length $h$ ending at step $N$ define
$$
 B_p(w)=\min_{a\in\mathbb F_p^\times/(\mathbb F_p^\times)^{11}}
 \sum_{y\bmod p\in a} C_w(y).
$$
In particular multiples of $p$ are excluded.

**Claim under Dedekind GRH.** If $N$ is the first failure, a set of primes of relative weight at least $1-1/(2N)$ satisfies
$$
 B_p(w)\ge g^h/13
 \quad\text{simultaneously for every }\lceil10000\log N\rceil\le h\le N.
$$
Thus for each candidate $N\equiv1\pmod3$ it suffices to exhibit primes of relative weight greater than $1/(2N)$ each with one deficient coset on one allowed suffix. The suffix and coset can depend on the prime. There is no requirement on other seeds. This test does not require the count $E_N$ as input. It is computationally much more expensive than direct finite iteration.

## Why carries work

For a word of length $h$ with $z$ zeros form $3^z$ integers
$$
 D(u)=\sum_{i<h}u_i 2^i3^{h-1-i},\quad u_i\in\{0,1,2\},\qquad u_i=0\text{ if }w_i=1.
$$
They are distinct by dividing a difference by the power of three at the last differing digit and reducing modulo three. Then
$$
 C_w(y)=3^{-z}\#\{(u,v):D(u)-D(v)=2^h y\}.
$$
Indeed $c_i=u_i-v_i$ has multiplicity $3-|c_i|$ at a free digit. Final integrality forces integrality at every earlier step by reduction modulo successive powers of two. In particular $C_w(0)=1$, every mass is at most one by injectivity, and $|y|<2\beta^h$ on the support. Cauchy on the $2^h$ residue occupancies gives
$$
 Z(w)\ge 3^z/2^h.
$$
At first failure $3E_N-N=-1$ and every earlier balance is nonnegative. Every nonempty suffix therefore has $3z\ge 2h+1$, forcing $Z(w)\ge3^{1/3}g^h$. This exponential lower bound counts many distinct carries even after deleting zero.

## Why eleven suffices

For any word with $Z\ge g^h$ normalize the nonzero masses to a probability $\mu$ by dividing by $M=Z-1\ge g^h/2$. Group the nonzero integers by rational eleventh-power ratios. Each class consists of signed eleventh powers times one fixed positive eleventh-power-free integer, so contains at most $2(2\beta^h)^{1/11}$ possible values. Thus two independent samples lie in the same class with probability at most
$$
 6\exp[-h(\log g-\log(\beta)/11)]<6N^{-20}.
$$
Here $\log g-\log(\beta)/11>0.002$. Eleven is the smallest prime degree giving a positive gap by this support argument.

For $y,z$ from different classes, $Q(t)=t^{11}-yz^{10}$ is irreducible over the rationals. Some prime valuation of $|yz^{10}|$ is not divisible by eleven. A monic factor of degree $1\le j<11$ would have constant term of absolute value $|yz^{10}|^{j/11}$, impossible. The polynomial discriminant has absolute value $11^{11}|yz^{10}|^{10}$ and hence log below $50N$.

For each prime, extend nonprincipal multiplicative characters by zero at zero. Orthogonality gives
$$
 \sum_{\chi^{11}=1,\ \chi\ne1}\chi(y)\overline{\chi(z)}
 =\#\{r\bmod p:Q(r)=0\}-1.
$$
This holds also when $p\mid yz$ or $p\not\equiv1\pmod {11}$, with both sides zero. It allows averaging over all primes without adjoining roots of unity to each field.

## Analytic estimate

Use the Dedekind hypothesis in the [reported OpenAI statement](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L223-L245). The argument here assumes this input. For each $Q$ as above, the linear polynomial $t$, and $\Phi_{11}$, the weighted root count over all primes in the interval differs from $X$ by at most $5\cdot10^4\sqrt X N(\log N)^2$.

Indeed the cyclotomic polynomial is irreducible by Eisenstein after translation, with discriminant of absolute value $11^9$. In each case the root field has degree $d\le11$ and discriminant bounded by the polynomial discriminant in absolute value. For $Y=X,2X$, [Grenié and Molteni, Corollary 1.2](https://sites.unimi.it/molteni/research/papers-pdf/33-molteni-Explicit_versions_of_the_prime_ideal_theorem_for_Dedekind_zeta_functions_under_GRH.pdf#page=2) give
$$
 |\psi_K(Y)-Y|\le\sqrt Y\left[(\log Y/(2\pi)+2)\log|\Delta_K|+
 ((\log Y)^2/(8\pi)+2)d\right].
$$
Prime ideal powers of norm $p^a$ with $a\ge2$ contribute at most $d\sqrt Y\log Y$ by summing over $p\le\sqrt Y$. The degree-one count equals the distinct root count off the polynomial discriminant by Dedekind factorization. Bad primes cost at most $50dN$. Substitute $\log Y\le11\log N$ and subtract at the endpoints to obtain the stated bound. In particular the weight $W$ of the primes $1\bmod 11$ exceeds $.09X$ since $\Phi_{11}$ has ten roots precisely there and zero elsewhere in this interval.

Write $m_a$ for the probability in coset $a$ and $l_p$ for the probability lost to multiples of $p$. Expanding the ten squares and applying the root estimate minus the linear case to pairs from different classes yields
$$
 \mathbb E_p\sum_{\chi^{11}=1,\ \chi\ne1}|\sum_y\mu(y)\chi(y)|^2
 \le 60N^{-20}+10^5(\log N)^2/(.09N^4).
$$
Same-class pairs cost at most ten each. Also $\mathbb E_p l_p^2\le\mathbb E_p l_p\le N/W$ by summing log prime divisors. Parseval says $11\sum_a(m_a-1/11)^2$ equals the sum of squares above plus $l_p^2$. A coset below $1/12$ forces this quantity above $1/1584$. The exceptional weight fraction is at most
$$
 1584\left(60N^{-20}+10^5(\log N)^2/(.09N^4)+1/(.09N^9)\right)<1/(2N^2).
$$
After multiplying by $N^2$ the expression decreases and is below $.336$ at a million. Union over at most $N$ suffixes and use $M/12\ge g^h/13$.

## What can already be bounded from above

For words $u,v$, $Z(uv)\le Z(u)Z(v)$. Indeed a nonzero initial carry $s$ entering $v$ asks for a difference congruent to $-3^{|v|}s$ modulo $2^{|v|}$. The corresponding autocorrelation of residue occupancies is at most its value at zero by Cauchy.

For uniform seeds modulo $2^h$ the bits are independent fair bits. Each word determines exactly one residue by the affine numerator congruence and integrality argument. Thus mean transition weights for $c=0,\pm1,\pm2$ are respectively $1,1/3,1/6$ subject to integrality. [Integer verification](check_carry.cpp) gives
$$
 \mathbb E Z_{66}\le3680222134855535/2^{48}<13.08<g^{66}.
$$
With $r$ steps remaining the future total depends only on the incoming carry modulo $2^r$ and is invariant under sign reversal. This justifies folding the states. The program rounds each mean transfer upward in units of $2^{-48}$ and checks overflow. A single mean step has row sum at most $4/3$. Independence and submultiplicativity now give for $h\ge10^6$
$$
 \mathbb E Z_h\le13.08^{h/66}(4/3)^{65}<g^h e^{-h/4000}.
$$
In particular the fraction of seeds with $Z_h\ge g^h$ is below $e^{-h/4000}$. The elementary binomial estimate for parity deficit itself is stronger. This estimate addresses a different event, large collision mass. Neither average singles out seven.

For seed seven, the same program checks every balance through a million, obtaining $E_{1000000}=499501$. At that horizon form $P$ by multiplying $Z$ on consecutive length-27 blocks and the final remainder. The exact denominator is $3^{N-E_N}$ before reduction. The binary lengths of the denominator and numerator of $(P/g^N)^3$ differ by 4735, so
$$
 Z_N(7)\le P<2^{-1578}g^N.
$$
Length 26 gives an inconclusive product above threshold. [Small independent checks](check_carry_primes.py) cover all words through length six and the character identity at sample primes. At length four seed 21 gives $Z=35/9$ and seed seven gives $5/3$. Both exceed $g^4$, so the elementary lower bound has no converse.

The remaining problem is to force a thin prime coset at seed seven on some allowed suffix for each later candidate, or bound the block product there. GRH supplies dispersion conditional on high mass. It gives no upper bound on that mass along the actual orbit. No higher abc exceptional locus or growing field degree occurs in the dispersion step.

### A whole interval certified by the block product

At every length-27 boundary $i$ track an upper bound on $2^{256}(P_i/g^i)^3$. Initialize at $2^{256}$ and multiply by the exact cubed ratio of each block, rounding up to an integer. The last boundary through a million where this bound exceeds or equals $2^{178}$ is 560898. From 560925 onward, each complete boundary thus gives $P_i/g^i<2^{-26}$. Each of the next at most 26 steps costs a factor at most $5/3<2$ by the maximal transition row sum. Consequently $Z_n(7)<g^n$ for **every** $560925\le n\le1000000$. This part is unconditional.
