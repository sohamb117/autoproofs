# Excluding algebraic relations between consecutive discounted blocks

This research argument assumes [Theorem A of the December Vojta manuscript](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L239-L251) for rational points. I have not audited that theorem. I also use the [pair escape lemma](pair_escape.md), based on the classical Subspace Theorem. No assumption on the real limit of the orbit is needed.

Write $a=2/3$, $b=\log_2 3$, $\alpha=b-1$, $d_0=7$, $2d_{l+1}=3d_l+w_l$, $w_l=d_l\bmod 2$, $U_l=a^l d_l$. For $0<i<j<N$ with $w_i=w_j=1$ put
$$
 X=U_i,\quad B=U_j-U_i,\quad C=U_N-U_j,\quad Z=U_N.
$$
These are unscaled differences in the same coordinate system, so $B=\sum_{i\le l<j}w_l a^l/3$ and analogously for $C$.

**Claim.** For every fixed nonzero $P\in\mathbb Q[B,C]$, once $i$ is sufficiently large, $P(B,C)\ne0$ whenever
$$
 i\le .571N,\qquad\text{or}\qquad w_{j-1}=1\ \text{and}\ i\le .5938 N .
$$
In particular this handles the translation-invariant relations among three normalized orbit values even when the indices satisfy a fixed rational ratio. It does not handle every exceptional polynomial in three variables. No quantitative dependence on $P$ is claimed.

## The surface and its heights

Suppose there is a countersequence with $i\to\infty$. Pass to one irreducible curve containing the pairs and to a subsequence. Both $B,C$ tend to zero through positive values and neither is constant. Infinitely many rational points imply geometric irreducibility. The pairs are integral outside 3. On the smooth completion of the normalization, take as boundary the union of poles of $B,C$. The lifted points are rational and integral outside a fixed finite set, by finiteness of normalization over the affine curve and spreading out. Omit singular points. By Vojta on the curve, $2g-2+\#\mathrm{poles}\le0$ counting geometric points. Otherwise the log canonical bundle is ample and tolerance $1/2$ with this bundle bounds heights outside finitely many points. Thus the curve is rational with one or two poles.

On the product of this curve with the $X$-line the resulting samples eventually avoid each fixed proper closed subset. Indeed any persistent curve there would give algebraic dependence between $X$ and $X+B$, violating pair escape. This also handles closed sets defined over a fixed number field by taking conjugates.

Use as boundary the vertical fibers over poles and any fixed additional finite set of parameter points, together with the zeros and poles of $X,Z=X+B+C$. Resolve with reduced total boundary. Outside fixed bad primes the boundary count is at most the sum of the parameter count and the log radical away from 2 and 3 of the two numerators. One may resolve by blowups over the boundary, which preserves the complement. All ample heights on the fixed model are $O(N)$ on a dense open by the rational inverse map and the sizes of the coordinates.

For any collection of logarithmic differentials $\omega_l$ on the parameter line supported at the vertical boundary, use the sections
$$
 \omega_l\wedge d\log X,\qquad \omega_l\wedge d\log Z .
$$
They extend as logarithmic top forms on the resolution. Indeed each differential used below is a logarithmic differential of a rational function with divisor in the boundary, possibly after a fixed field extension. In a local parameter $t$, write $\omega_l=f_l(t)dt$. Their projective height is
$$
 h([X:Z])+h([f_l(t)]_l),
$$
by the product formula and $dt\wedge dZ=dt\wedge dX$. It is bounded above by the log canonical height plus $O(1)$ on a dense open by comparison with the section norms. Sections over a fixed splitting field give the same height comparison after base change. Vojta applies to the rational samples with any fixed positive tolerance.

For $l>0$ let $L_l$ be one plus the last one before $l$. Then $U_l$ has reduced denominator $3^{L_l}$ by the unique last digit. Put $J=L_j$, $K=L_N$. The denominators of $B,C$ are exactly $3^J,3^K$ because $L_i<J<K$. Put $G=\gcd(\mathrm{num}(X),\mathrm{num}(Z))/2^i$. Since $v_2(X)=i$, $v_2(Z)\ge N$ and $7\le X<Z\le8$, we have
$$
 h([X:Z])=bK-i-\log_2 G+O(1).
$$
The two numerators contribute to the truncated count at most
$$
 \alpha i+bK-N-\log_2 G+O(1).
$$
Here $G$ is odd and coprime to 3. Dividing the product of the stripped numerators by their gcd still retains each prime. Subtracting, with $R$ the parameter count outside the fixed places, gives
$$
 N\le bi+R-h([f_l(t)]_l)+o(N). \tag{1}
$$
The error follows by taking arbitrarily small fixed tolerances along the generic sequence.

For two geometric poles take the differential with simple poles at those two points and no others, over a splitting field. Then $R=0$ and (1) contradicts either cutoff. Also, in either case adding the zeros of $B$ and using $d\log B$ yields $N\le bj+o(N)$ since its stripped numerator is at most $3^J a^i/2^i=3^{J-i}$. Thus $j-i$ tends to infinity under either cutoff.

## One pole

Choose a rational parameter $t$ putting the unique pole at infinity. Now $B=F(t), C=G_1(t)$ are fixed polynomials of degrees $d,D$. The parameters are integral away from a fixed set and bounded at the real and 2-adic places since $B$ is bounded there. At 3 the leading terms dominate for large samples, so
$$
 h(t)=bK/D+O(1),\qquad J=dK/D+O(1),\qquad d\le D.
$$
Here $h(C)=bK$ since $0<C<1$, and likewise for $B$.

Pass to limits at 2 and infinity. At each place the parameter approaches a common root with multiplicities $r_v,s_v$ in $F,G_1$. Since $v_2(B)=i$, $v_2(C)=j$ and $a^i/3\le B\le a^i$, $a^j/3\le C\le a^j$, local factorization gives
$$
 j=(s_v/r_v)i+O(1).
$$
Thus the ratios agree and exceed one. Use the larger of the two $r_v$ as $r$ and its corresponding $s$ so $1\le r\le d$, $r<s\le D$.

Add all $q$ distinct geometric roots $z$ of $F$ to the vertical boundary. The forms $dt/(t-z)$ give projective height $(q-1)h(t)+O(1)$ since after clearing denominators their coefficients span the polynomials of degree at most $q-1$ by evaluation at the roots. The parameter count is bounded by
$$
 R\le q h(t)-i/r_2-\alpha i/r_\infty+O(1).
$$
Indeed use the numerator of the squarefree part of $F$ evaluated at $t$. Its denominator has at most $q h(t)$ bits up to a constant. Its real magnitude is of order $2^{-\alpha i/r_\infty}$ and its 2-adic order is $i/r_2+O(1)$. These estimates also work for irrational roots since the polynomial is rational.

Consequently
$$
 N\le b\left((1-1/r)i+K/D\right)+o(N). \tag{2}
$$
For $D\ge32$ even $i/N\le .5938$ gives a contradiction. For $2\le D<32$ use $K\le N$ and $r\le D-1$ to rule out $.571$. For the stronger hypothesis $J=j$, put $u=K/(DN)$. We then have $i/N=urd/s+o(1)$ and $u\le\min(1/D,.5938s/(rd))+o(1)$. Substitution in (2) gives a maximum below one, attained in the finite relaxation at $(D,d,r,s)=(5,4,4,5)$. The [rational checker](check_block_curve.py) bounds $b$ by $1.58497$ from above and verifies both maxima, respectively $0.999588$ and $0.999978$ rounded upward. It also checked the height and valuation identities on 36,064 triples from four seeds through horizon 64. This is independent of the geometric input.

## Scope

The result excludes any fixed finite set of exceptional curves in the two adjacent block sums in this range. The first input $X$ can still occur separately in an exceptional equation. In particular the proof uses pair escape to rule out curves on the parameter surface, and does not extend automatically to arbitrary exceptional surfaces in $(X,B,C)$. The claim gives no estimate uniform in the degree or number of blocks and does not establish the required parity density.

## A simultaneous radical inequality

One consequence does allow double counting to be removed across the two blocks. Write $B=A/3^J$, $C=L/3^K$ in lowest terms. For any fixed finite nonempty sets $I,M$ of positive integers define
$$
 P=A L\prod_{e\in I}(e3^J-A)\prod_{f\in M}(f3^K-L).
$$
Let $\rho$ count each prime above 3 once by multiplication. Throughout the ranges of the claim, as $i\to\infty$,
$$
 \log_2\rho(P)\ge b(|I|J+|M|K)-o(N).
$$
Apply the same Vojta inequality on the product of two projective lines, with boundaries $\{0,\infty\}\cup I$ and $\{0,\infty\}\cup M$ respectively. The log canonical bidegree is $(|I|,|M|)$. Every fixed exceptional closed set on the affine chart lies in a polynomial zero set excluded above. Outside a fixed finite prime set, boundary contact requires a prime of $P$. This proves the estimate. In particular the logarithmic loss from powers and coincidences outside 2 and 3 in this entire product is at most
$$
 b\big((J-i)+(K-j)\big)+o(N),
$$
by stripping $2^i,2^j$ from $A,L$ and using the real bounds for $B,C$. The leading allowance does not increase with the number of fixed translates. Separate applications of abc would not account for overlaps across the two lists.
