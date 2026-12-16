# A single absolutely summable trace of asymmetries of Dirichlet zeros

This is a pointwise reduction for seven. It uses only the five prescribed initial parities 11101. No orbital prefix of growing length is needed. The result is unconditional if full complex zero locations are used. Under Dirichlet GRH it is a finite-height sine sum at each conductor level. The bound deciding non-halting is open.

## The scalar

At $N=13+3k$, $k\ge0$, take all ordered forests of eight full ternary trees with $k$ internal vertices in total. Record preorder with internal bit 1 and leaf bit 0 and prepend 11101. For each word $w$ put
$$
 r=-\sum_{i<N} w_i 2^i 3^{-i-1}\pmod{q},\quad q=2^N.
$$
Write $A_N$ for the resulting residue set. For **all** characters modulo $q$ set
$$
 c_{N,\chi}=\frac1{2^{N-1}}\sum_{r\in A_N}\overline{\chi(r)}.
$$
Only nonreal characters will be used. For each such character take the nontrivial zeros $\rho$ of its inducing primitive Dirichlet function, counted with multiplicities, and set $z_\rho=(\rho-1/2)/i$. Use natural logs and define
$$
 a=\ln 7,\qquad T_N=(240+\ln(400N))/3,\qquad
 H(z)=\sqrt{2\pi/48}\,\exp(-z^2/96-e^{-240}\cosh(3z))\,2i\sin(az).
$$
Form the real numbers
$$
 Z_N=-\frac{\sqrt7}{\ln7}
 \sum_{\chi\ {\rm nonreal}\bmod 2^N} c_{N,\chi}
 \sum_{|\Im\rho|\le T_N} H(z_\rho).
$$
The two characters in each conjugate pair give conjugate contributions. For a single character its zeros are symmetric under $\rho\mapsto1-\bar\rho$, so the inner sum is purely imaginary. Under GRH simply take $z_\rho=\Im\rho$. The odd sine then measures the imbalance between ordinates above and below the real axis for each individual nonreal character. One must not symmetrize the ordinates within that character.

**Claim.** Write $\tau(7)$ for the first zero of the walk of initial height one with increments $3(d\bmod2)-1$ and update $d\mapsto\lceil3d/2\rceil$, started at seven. Then
$$
 \boxed{\sum_{N=13,16,\ldots}|Z_N-\mathbf1_{\tau(7)=N}|<10^{-12}.} \tag{1}
$$
In particular the series is absolutely convergent **in the grouping by horizon**. The individual character terms are not claimed absolutely summable over all levels. Each of the two tests
$$
 \sum_N Z_N<1/2,\qquad \sum_N|Z_N|<1/2
$$
is equivalent to non-halting. In the safe case both sums have magnitude below $10^{-12}$. In the failure case both are within $10^{-12}$ of one. This does not yield an effective convergence rate for the grouped trace, since a single possible later spike still has to be excluded.

## The forest and the functional equation

As in [the primitive trace](primitive_trace.md), the inverse parity formula is bijective, since solving the affine recurrence backwards and reducing modulo two recovers each bit. Starting at 7, the first five inputs are 7, 11, 17, 26, 39. Height after them is 8. Thus $A_N$ consists precisely of the $d\equiv7\bmod32$ with first hit at $N$. For any fixed odd $d$, let $F_N(d)=\mathbf1_{A_N}(d\bmod q)$. The two key disjointness bounds are
$$
 \sum_N F_N(d)\le1,\qquad \sum_N F_N(d^{-1})\le1.
$$
The second uses compatible inverses across powers of two. Two hits at distinct lengths would give a single integer representative at the longer length hitting first at two different times. The direct residues are $7\bmod32$, the inverse residues $23\bmod32$. In particular at $d=7$ there is no inverse contribution. All other positive arguments on either support are at least 23.

Write
$$
 K(x)=\frac1{\sqrt{2\pi\cdot48}}\int_{\mathbb R}
 \exp(-t^2/96-e^{-240}\cosh(3t))e^{-itx}\,dt,\qquad
 J(x)=K(x-a)-K(x+a).
$$
Then $J$ is the Fourier transform of $H$ with factor $1/(2\pi)$, and is odd. The explicit formula for the full inner sum is
$$
 \sum_\rho H(z_\rho)
 =-\sum_{d\ge3,\ d\ {\rm odd}}\frac{\Lambda(d)}{\sqrt d}
   [\chi(d)-\bar\chi(d)]J(\ln d). \tag{2}
$$
For clarity, integrate $H((s-1/2)/i)$ against the completed logarithmic derivative on the lines $\Re s=1.01,-.01$, dividing by $2\pi i$. The [Dirichlet functional equation](https://dlmf.nist.gov/25.15) reflects the left line to the right with character $\bar\chi$. Oddness gives the difference of the two logarithmic derivatives, so conductor and gamma terms cancel individually. Both characters are induced from the same modulus, a positive power of two, and their Euler series omit exactly the even arguments. The Euler product on the right line and Fourier inversion give (2). This use of the explicit formula needs no growth assumptions beyond the usual contour shift for primitive Dirichlet functions. On $|\Im z|\le.51$ the real part of $\cosh(3z)$ is positive, so the test decays at least as fast as a Gaussian there. The horizontal edges can be taken at heights avoiding zeros, using the standard local logarithmic derivative estimate. The transform on this strip also gives absolute convergence of the prime sum. For real characters the difference on the right is identically zero, including for the principal character, so they can be included algebraically on that side.

By Fourier inversion on the units the whole zero sum after weighting and normalization, before truncation, is
$$
 Z_N^\infty=\frac{\sqrt7}{\ln7}
 \sum_{d\ge3,\ d\ {\rm odd}}\frac{\Lambda(d)}{\sqrt d}
 [F_N(d)-F_N(d^{-1})]J(\ln d). \tag{3}
$$
This expression has a single distinguished positive argument 7. All estimates of other arguments below are summed over **all** horizons at once.

## Bounds at the primes

The unmodified Gaussian transform is $K_0(x)=e^{-24x^2}$. Moving the contour by $.51$ toward the decaying side gives
$$
 |K(x)-K_0(x)|\le e^{-64}e^{-.51|x|}.
$$
Indeed for $\Re w\ge0$ use $|1-e^{-w}|\le\min(2,|w|)\le\sqrt{2|w|}$, with $w=e^{-240}\cosh(3z)$. The remaining Gaussian integral costs at most
$\sqrt2\,e^{-120+.51^2/96}\mathbb E e^{1.5|X|}$ for $X$ normal with variance 48. This is at most $2\sqrt2 e^{-120+.51^2/96+54}<e^{-64}$. Hence both translated kernel errors in (3), summed absolutely by disjointness, cost at most
$$
 2\cdot 2\cdot 4 e^{-64}\sum_{d\ge2}(\ln d)d^{-1.01}<10^{-20},
$$
using $\sqrt7/\ln7<2$, $7^{.51}+7^{-.51}<4$ and the integral bound $10002$ for the series.

At 7 the Gaussian gives $1-e^{-24(2\ln7)^2}$ after normalization. For $d\ge23$ we have
$$
 e^{-24\ln^2(d/7)}\le e^{-33}(d/23)^{-56}
$$
by $\ln(23/7)>1.18$ and convexity. The other translate is smaller. Using $\ln d/\sqrt d\le1$ the total off-seed loss is bounded by $8e^{-33}(1+23/55)<10^{-13}$. The bounds count all integers, without needing a prime-density estimate.

## Bounds at the zeros

For $z=t+iy$, $|y|\le1/2$, $|t|\ge T_N$, one has
$$
 |H(z)|\le 3 e^{-t^2/96} e^{-14N}
$$
because $\cos(1.5)>.07$ and $|2\sin(az)|\le 2e^{a/2}$. For primitive conductor $q_*\le2^N$ the [real-part logarithmic derivative identity](https://www.cs.uleth.ca/~kadiri/articles/explicit_zerofree_regions_for_dirichlet_l_functions.pdf#page=21) gives
$$
 \sum_{\rho=\beta+it}\frac{2-\beta}{(2-\beta)^2+t^2}
 =\tfrac12\ln(q_*/\pi)+\tfrac12\psi((2+e_\chi)/2)+\Re L'/L(2,\chi)
 \le N
$$
for $N\ge13$, where $e_\chi$ is the parity. This follows also by reflection of the logarithmic derivative of the completed function and its Hadamard product. Use the absolute Euler series bound 2 and the digamma bound 1. Each summand is at least $1/(2(1+t^2))$ for $0\le\beta\le1$. Since $(1+t^2)e^{-t^2/96}\le96$, the removed tail for one character has magnitude at most $576N e^{-14N}$. Parseval gives $\sum_\chi|c_{N,\chi}|\le\sqrt{|A_N|}\le2^{N/2}$. Even summing over every integer $N\ge13$, the normalized truncation error is below $10^{-60}$. Combining the three error bounds proves (1).

## Why the alternating windows do not multiply the evidence

For the [earlier half-prefix kernel](low_zeros.md) the normalized integrals at centers $k\pi/\ln7$, including their prescribed signs, are all within $e^{-.004N}$ of the same number $f(7)$. Any two differ by less than $2e^{-.004N}$. The carrier frequency is the prime itself. Independence of those windows cannot be inferred from their disjointness. The new test uses an odd kernel to distinguish the two prime directions and uses first-hit disjointness across horizons, which is a deterministic property.

## Checks and what remains

[The verification script](check_odd_trace.py) checks the numerical margins with rational bounds. At $N=13,16,19$ it independently compares the forest counts 1, 8, 52 to integer iteration and tests Fourier reconstruction of $F_N(d)-F_N(d^{-1})$ over all units.

For a primitive character modulo 32 with $\chi(-1)=1$, $\chi(5)=e^{2\pi i/8}$, the script samples the real Hardy function on two grids and bisects its sign changes to test (2). Both grids found 133 sign changes in $[-T_{13},T_{13}]$. The resulting numerical zero sum was $-1.3696651767570192i$ and the Gaussian prime approximation through 500 was $-1.369665176757031i$. This checks the odd sign, conjugation, and Fourier normalization on one example. The search cannot certify that all zeros were found. It does not evaluate the full grouped trace.

A quantitative bound on $\sum_N |Z_N|$ better than $1-10^{-12}$ would suffice. The derivation only gives $1+10^{-12}$, and estimating each individual zero term by magnitude loses the cancellation used to obtain even that bound.
