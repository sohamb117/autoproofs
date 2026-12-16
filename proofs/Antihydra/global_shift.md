# Global independence after a common parity-preserving shift

Research proof for review. I use the [moving binary forms statement in the OpenAI abc manuscript, lines 179–188](https://raw.githubusercontent.com/openai/math/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex), only over the rationals with degree four and $\eta=1/10$. The prime estimates also assume the [reported extended RH](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L224-L245) for quadratic fields and the rationals. I have not independently audited those proofs. The rank certificate on a finite matrix below is unconditional.

## A whole prefix at once

Let $d_0=7$, $w_i=d_i\bmod2$, $2d_{i+1}=3d_i+w_i$, $E_n=\sum_{i<n}w_i$. For one horizon $N$ and a positive integer $u$ take the shifted pair
$$
 D_i=d_i+2^{N-i}3^i u,\quad X_i=D_i+1,\qquad 0\le i\le N.
$$
They follow the ceiling and floor maps respectively. Every input parity through step $N-1$ is unchanged. Define
$$
 A_i=6D_iD_{i+1},\qquad B_i=6X_iX_{i+1}.
$$
At each step exactly one is square. For $w_i=0$ it is $A_i$, for $w_i=1$ it is $B_i$, and the other is a product of two consecutive positive integers.

**Claim under moving forms.** For all sufficiently large $N$, all but a fraction $O((\log N)^4/N)$ of shifts $1\le u\le N^4$ give **joint independence of the $N$ nonsquare entries modulo rational squares**, even after adjoining 2 and 3. In fact the $N+2$ distinct endpoint representatives defined below each have a prime above 3 of odd multiplicity dividing no other representative. A single shift works simultaneously on all subintervals. There is no assertion of independence at $u=0$ or $1$ for arbitrary $N$.

The [earlier unshifted argument](path_rank.md) treated windows of order $\sqrt t$ at starting time $t$. The shifted starting value is an odd multiple of seven if $7\mid u$. All conclusions about fractions hold also in that subfamily by multiplying the exceptional fraction bound by at most eight. The multiplier is then $1+2^N(u/7)$, so the adversarial multiplier 3 is outside this construction.

## Which primes could be shared?

Use the two initial values 7 and 8 at time zero, and one value $v_i=d_i+1-w_{i-1}$ at each time $1\le i\le N$. These are the unshifted representatives. The new value is on the left path if $w_{i-1}=1$, and on the right otherwise. The other endpoint is simply multiplied by $3/2$. A representative $v$ introduced at time $i$ becomes
$$
 V(u)=v+2^{N-i}3^iu.
$$
At times $i\le j$, for distinct representatives $v,v'$,
$$
 0<|2^{j-i}V'(u)-3^{j-i}V(u)|
 =|2^{j-i}v'-3^{j-i}v|\le3^{j-i}. \tag{1}
$$
Indeed the intervals $(2/3)^i[d_i,d_i+1]$ are nested and each new endpoint lies strictly inside the previous interval. All the intervals are translated by $2^Nu$ under the shift.

Fix one representative. Let $\mathcal P$ be the primes above 3 dividing any of its $N+1$ nonzero differences in (1). These are independent of $u$ and
$$
 \sum_{p\in\mathcal P}\ln p\le N(N+1)\ln3.
$$
Every shared prime above 3 belongs to this set.

## The moving forms step

Reduce $v/(2^{N-i}3^i)$ to $a/b$. The denominator is supported on 2 and 3, and $v\le8(3/2)^i$ gives $b\ge 2^N/8$ and $a\le b$ for $N\ge3$. Put $L=\ln b$. I claim that at most two shifts in $[1,N^4]$ have
$$
 \ln\operatorname{sf}(a+bu)\le L/5 ,
$$
where $\operatorname{sf}$ is the product of primes of odd valuation. Otherwise choose three distinct such shifts and use
$$
 F(X,Y)=Y\prod_{\ell=1}^3(X+u_\ell Y),\qquad P=(a:b).
$$
Its four projective roots are distinct and $h(F)=O(\ln N)$ uniformly. By the stated theorem and $\operatorname{rad}(z)\le\sqrt{z\operatorname{sf}(z)}$,
$$
 1.9L\le\ln6+\sum_{\ell=1}^3\ln\operatorname{rad}(a+bu_\ell)+O(\ln N)
 \le1.8L+O(\ln N).
$$
This is impossible uniformly for large $N$. The discarded common factor of $v$ and $2^{N-i}3^i$ uses only 2 and 3. Thus except at those two shifts, a representative without a private prime must have
$$
 S(u)=\sum_{p\in\mathcal P,\ p\mid a+bu}\ln p\ge L/5-\ln6\gg N.
$$

## Simultaneous control over all representatives

For $U=N^4$, two distinct primes in $\mathcal P$ both divide $a+bu$ at most $U/(pq)+1$ times by CRT. The single-prime bound is $U/p+1$. Therefore
$$
 \sum_{u\le U} S(u)^2
 \le U\left[\left(\sum_{\mathcal P}\frac{\ln p}p\right)^2+
                 \sum_{\mathcal P}\frac{\ln^2 p}p\right]
       +\left(\sum_{\mathcal P}\ln p\right)^2
 \ll U(\ln N)^4+N^4.
$$
For the bracket sum over all integers up to $N^3$ by integral comparison. Above $N^3$ use the total log bound and the decrease of $\ln p/p$. Hence for each endpoint the number of bad shifts is $O(1+U(\ln N)^4/N^2+N^2)$. Taking the union over all $N+2$ proves the private-prime assertion. This use of the second moment is important because a first-moment union bound loses the saving. More generally any polynomial $U\gg N^{3+\delta}$ works for fixed $\delta>0$ with exceptional fraction $O((\ln N)^4/N+N^3/U)$.

Contract each multiplication by $3/2$ on either path. The other moves form two paths on the representatives. A nonempty selection of active edges has a vertex of odd selected degree. Its private prime appears to odd valuation in the selected product, since the stationary multiplications and factors 6 are units there. This proves independence.

## A global prime test at the critical tilt

Use a fixed nonnegative smooth function supported inside $(1,2)$ with positive integral and draw primes with weights $(\ln p)W(p/Y)$, $Y=2^N$. For each prefix let $P_{n,N}(u)$ be the probability that $(A_i/p)=+1$ for all $i<n$. Let $R_n(u)$ be the rational squareclass rank of those $A_i$. Under the stated RH assumption, uniformly in all these shifts and $n\le N$,
$$
 P_{n,N}(u)=2^{-R_n(u)}+O(N^2 2^{-N/2}).
$$
Indeed expand the product of $(1+(A_i/p))/2$ outside primes dividing the entries. Such excluded primes together have weight $O(N^2/Y)$ after normalization because $\ln\prod_{i<N}A_i=O(N^2)$. The fraction of square subproducts is $2^{-R_n(u)}$ by rank-nullity. For nonsquare products $M$ the weighted average is $O(\ln(2M)/\sqrt Y)$ by the [smoothed quadratic prime estimate](varying_prime.md#2-the-prime-average). This follows by applying the Dirichlet explicit formula to the fundamental discriminant of the squarefree part. The [functional equation](https://dlmf.nist.gov/25.15) and completed logarithmic derivative at 2 bound the sum over zeros with weight $(1+\gamma^2)^{-1}$ by $O(\ln(2M))$ under RH, and smoothness gives this decay in the test transform. Prime powers of exponent at least two contribute $O(\sqrt Y)$ before normalization by the elementary Chebyshev bound. The expansion coefficients have sum one.

Take the median over $u$ **after** taking the prefix maximum. Because more than half of all shifts have $R_n(u)=E_n$ for every $n\le N$, the following approximation is uniform in the horizon, including a possible late first failure:
$$
 \boxed{\operatorname{median}_{1\le u\le N^4}
 \max_{1\le n\le N}2^{n/3}P_{n,N}(u)
 =\max_{1\le n\le N}2^{n/3-E_n}+O(N^2 2^{-N/6}).}
$$
The quantity inside the right maximum is exactly the product of the proposed weights $4/3,2/3$ divided by $(32/27)^{n/3}$. Thus a liminf below $1.1$ for the left side is equivalent to survival. Survival bounds the limit by one. A failure makes the liminf at least $2^{1/3}$. The earlier [prime stopping test](prime_exit.md) on the unshifted path only gave the sufficient direction through a rank upper bound. Here the shift removes any rank loss for a strict majority. The moving-form threshold has not been evaluated.

There is also a version with no external hypothesis, by taking limits over primes at each fixed $N$ first and then using an unbounded range of shifts. For fixed $N$, each nonempty selection has a squareclass given by a positive constant times a product of distinct affine linear factors in $u$, at least two by the path argument. Alternatively one may use private primes directly. Choose a different prime for each representative avoiding 6 and all the differences in (1). Impose valuation exactly one at its assigned prime by CRT modulo its square. Infinitely many shifts work. Taking an infimum over all positive shifts of the maximum of the limiting prime probabilities, weighted as above, then gives the exact right maximum by $R_n(u)\le E_n$ and the prime number theorem in progressions. This latter argument gives neither the polynomial search interval nor the uniform finite prime scale.

## Checks and scope

[The verification script](check_global_shift.py) checks the determinant identity, the shift recurrence, and private prime witnesses for 500 shifts at each of three horizons. The numbers with every private prime present were 459, 483 and 494 at $N=8,12,16$. Using shift one and the first $N+32$ usable primes above a million it certifies the following joint and separate binary ranks by modular exponentiation and XOR elimination.

| $N$ | Joint | Left | Right | Last prime |
|---:|---:|---:|---:|---:|
| 64 | 64 | 33 | 31 | 1,001,267 |
| 256 | 256 | 132 | 124 | 1,003,753 |
| 1,024 | 1,024 | 514 | 510 | 1,014,229 |

Full joint rank certifies the corresponding counts on every subinterval. The finite checks do not verify the reported theorems. Independence alone gives no directional preference to the left path. The missing estimate is an upper bound on the displayed median for seven.
