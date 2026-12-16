# An effective sparse approximation bound for the orbit of 8

Research draft, subject to review. This is a proposed consequence of [Theorem A of OpenAI's December 11 Vojta manuscript](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L253-L268). I assume that theorem here. I have neither audited its proof nor formally verified the argument below. The point of using the reported result is effectivity. The ordinary qualitative estimate for fixed patterns is also accessible by the classical Subspace Theorem.

## Claim

Fix a number of pieces $k$, a period cap $P$ and rational $\delta>0$. If the $n$ parity digits starting at $t$ in the orbit of 8 are a concatenation of at most $k$ pieces of periods at most $P$ (partial copies allowed), then
$$
 n\le (1+\delta)t\log_2(3/2)+C(k,P,\delta)
$$
with an effectively computable constant. The leading coefficient is independent of the number of pieces. The constant is not uniform. In particular the argument cannot be applied with $k$ proportional to $n$ to prove survival.

Here is the more general arithmetic statement I use. Write $a=2/3$ and take a fixed finite list of rational coefficients. For integers $b\ge 2$, let $L=\sum c_i a^{r_i}$ with $0\le r_i\le n$. Assume no initial sum (including all terms up to any given exponent) equals $b$. If $b\ne L$ and $v_2(b-L)\ge n$, then
$$
 n\log 2\le (1+\delta)\log b+C.
$$
For the orbit, put $b=x_t$. Extend each piece periodically both ways. Its bounded reference values $z_i$ are as in [the two-piece argument](note.md). Subtract $z$ on each piece and telescope backwards. $L$ is the first reference value plus the jumps (new minus old reference value) at internal junctions multiplied by $a^{r_i}$ with $r_i$ the position of that junction relative to $t$. Thus $b-L=a^n(x_{t+n}-z_{t+n})$ is nonzero, and the denominator of the final reference is odd. No initial sum equals $b$, since truncation after a junction leaves the positive power-scaled difference between the orbit and the new reference there. There are finitely many lists. Finally $x_t\le8(3/2)^t$.

## Sparse sums

Heights below are absolute logarithmic heights. For rational coefficients of height at most $B$, a nonzero sum of at most $m$ terms $c_i a^{r_i}$ has
$$
 v_2(\text{sum})=r_{\min}+O_m(B+1),\quad
 v_3(\text{sum})=-r_{\max}+O_m(B+1)
$$
after removing all zero subsums. Indeed, strip the lowest exponent. If the gap to the second term exceeds twice the coefficient height in base 2, the first term determines the valuation. Otherwise merge them into a single term of height $O(B+1)$ after factoring out the first power. Repeat, reversing the order at 3. The constants are effective. In a zero sum of nonzero terms there must likewise be two distinct term indices with exponents within $O_m(B+1)$, by the lowest-term test. These facts allow arbitrary signed exponents.

## First application of Vojta

Remove zero subsums from $L$ and use finitely many sublists. If $L=0$ the result is immediate. Put $R=\max r_i$, $H=n+\log b+1$. Work in the torus of coordinates $y_i=a^{r_i}$ and the affine coordinate $b$. We prove the inequality on each irreducible closed subvariety by induction on dimension. Work over $\mathbb Q$, discarding proper closed sets to the induction whenever necessary. Use the sublist under consideration for the whole induction.

If $b$ is transcendental over the function field of the projected variety $Y$ of the $y_i$, the variety is $Y\times\mathbb A^1$. Choose $d=\dim Y$ algebraically independent coordinates of $Y$, with $\omega$ the wedge of their logarithmic differentials (1 if $d=0$). On a smooth projective resolution use as reduced boundary the total inverse image of the torus boundary and $b=0,\infty,b=L$, with normal crossings. The two top forms
$$
 \omega\wedge d\log b,\qquad \omega\wedge d\log(b-L)
$$
are log canonical sections. Their ratio gives height $h([b:b-L])=h([b:L])+O(1)$, bounded above by the log canonical height plus a constant off their base locus. This follows place by place from the section norms. The ratio uses that $dL\wedge\omega=0$.

Apply Theorem A on this model with $S$ containing 2, 3, infinity and the finitely many bad primes. A prime outside $S$ meeting the boundary divides $b$ or the numerator of $b-L$, since the $y_i$ are units. The numerator has size at most $O(b3^R)$ and is divisible by $2^n$ up to fixed denominator factors. Thus the truncated count is at most
$$
 2\log b+R\log3-n\log2+O(1).
$$
On the other hand $h([b:L])\ge\log b+R\log3-O(1)$ subject to a correction **if common factors cancel**. More precisely, take $M=D3^R$ with fixed $D$ clearing the coefficients, $T=ML$ and $G=\gcd(Mb,T)$. Then the lower bound loses $\log G$. The count above saves at least $\log G-O(1)$ too. Indeed $v_3(T)=O(1)$ by the sparse sum estimate, and at 2 one must avoid double counting the saving. If $b$ has large 2-part, its own count saves $v_2(b)\log2$ besides the $2^n$ in $M(b-L)$. Outside 2 and 3 the product $b\cdot M(b-L)$ may be divided by their gcd while retaining all prime factors, and $G$ divides $M\gcd(b,M(b-L))$ with its part from $M$ bounded by $\gcd(M,T)=O(1)$. Equivalently use $G\le\gcd(M,T)\gcd(b,M(b-L))$. This proves
$$
 n\log2\le\log b+\epsilon H+O_\epsilon(1)
$$
off an effective proper closed set, for arbitrarily small rational $\epsilon$. An ample height on any fixed resolution is $O(H)$ on a dense open by the rational inverse map. Choosing $\epsilon$ small gives the claim.

The remaining case is that $b$ is algebraic over the projected coordinates. The lemma below shows $h(b)\le\epsilon H+O_\epsilon(1)$ off another effective proper closed subset. Then $n\le C_0(h(b)+1)$ by the following direct variant of the sparse sum estimate. Keep the constant term $b$ and merge from the left in order of increasing exponents, inserting the minus signs of $-L$. The accumulated coefficient never vanishes by the initial sum hypothesis. If the next power has greater valuation than the accumulator, the valuation is decided. Otherwise its exponent is at most the height of the accumulator in base 2 plus a fixed constant, so the updated height is bounded by a fixed multiple of the previous height plus a constant. The list length is fixed. This proves the estimate, using the original list before zero subsums were removed. Choose the tolerance small enough to absorb the resulting multiple of $n$. The case $L=0$ was already handled.

## Small-height lemma for the algebraic case

Let $y_1,\ldots,y_d$ be algebraically independent coordinates on a generically finite cover of a torus over $\mathbb Q$, specialized to integral powers of $a$ with exponents of absolute value $O(H)$. Suppose a rational function $b$ on this cover takes integer values at the points in question. On a dense open, for every rational $\epsilon>0$,
$$
 h(b)\le \epsilon H+C_\epsilon.
$$
Both the open and the constant are effective under Theorem A. A transcendence basis of the original projected coordinates suffices. The small-height assertion concerns only the specified points outside the exceptional set.

Here are details of the argument. Use the following convention to keep track of effectivity. A quantity is small if it is bounded by $\epsilon H+C_\epsilon$ for every positive rational tolerance, off a computable proper closed set depending on that tolerance. A finite list of fixed multiples and sums of small quantities stays small. Finite alternatives involving small quantities can be used by first building the finite tree of algebraic operations, then choosing input tolerances small enough to attain the desired output tolerance. All the operations below use fixed rational functions and linear height estimates. No branching degree depends on the final tolerance.

We prove an intermediate assertion. If a rational function $f$ has small pole count **with multiplicities outside $S$**, it is a finite sum of rational powers of the $y_i$ with coefficients of small height at the points, on finitely many alternatives. The identities may be taken in a fixed algebraic extension, with compatible choices of roots. More precisely the coefficients are algebraic over a field generated by monomials of small height. For rational point evaluation, the pole count means the sum of negative valuations times log prime, with signs reversed. After a finite field extension use normalized places.

Choose independent monomials $u$ of small height, initially none, and complete their saturated lattice to a basis $(u,z)$ by integer monomials. Saturation preserves small height. An algebraic function over $\mathbb Q(u)$ has small height on the open where a defining polynomial specializes nontrivially, by the elementary root height bound. If a new small function $g$ transcendental over $\mathbb Q(u)$ is obtained, eliminate to a nonzero relation
$$
 \sum_j A_j(u,g)z^{m_j}=0
$$
with distinct exponent vectors and nonzero polynomial coefficients at the generic point. Discard their zeros and poles. The coefficients have small height. For rational functions this is the lowest-term test above. For algebraic ones use any place above 2 in the bounded-degree extension, where the logarithmic absolute values of the coefficients are bounded by degree times height. Two exponents of $a$ must be close, so one of the finitely many nontrivial characters $z^{m_i-m_j}$ is small. Adjoin this character, saturate and restart. Each such step increases the rank of $u$.

For fixed $u$, induct on the number of free coordinates $z$. The case of none is immediate. Use a smooth projective model of the function field finite over $\mathbb Q(u,z)$ in the field-theoretic sense. Resolve the maps to each projective line and the support of the torus boundary and poles of $f$. Write $D$ for this reduced normal crossings boundary and
$$
 \Omega=\bigwedge d\log u_i\wedge\bigwedge d\log z_j,\qquad
 E=\operatorname{div}_{K+D}(\Omega)\ge0.
$$
Theorem A gives small $h_E$ because the boundary count outside $S$ is small. Indeed the torus coordinates are units there and contacts with poles are counted by the pole height outside $S$. One can work on the original cover for rational functions. For algebraic functions on auxiliary covers use Theorem A for bounded degree, **taking care of the discriminant**, as specified below.


Only Kummer extensions of torus coordinates will be needed for points in this induction. They specialize into a fixed number field generated by a bounded root of $2/3$ and roots of unity. Thus their discriminants are bounded. Passing to a lower-dimensional image uses the images of those same points, not arbitrary lifts. A proper exceptional set there pulls back to a proper set by dominance. The image of a proper exceptional set on a generically finite cover is contained in a proper set on the base after taking closure. Heights on all models are $O(H)$ on suitable opens by generically finite projection, root height bounds and rational maps.

For a rational vector $w$ write $D_w$ for the Euler derivation taking a torus character $y^m$ to $(w\cdot m)y^m$, extended uniquely through the finite separable field extension. Every fixed iterated Euler derivative of $f$ still has small pole count outside $S$. To see this, off $E$ the logarithmic differentials are a basis of the logarithmic cotangent bundle, so their dual fields preserve the ideals of the boundary components and cannot worsen the order of a pole along them. Away from the boundary the fields are regular off $E$. Thus the pole divisor is dominated by the original polar divisor plus a fixed multiple of $E$. Local height comparison, with finitely many bad primes in $S$, proves the assertion.

We now construct a product $T$ of constant-coefficient first-order Euler operators in the free directions with $Tf$ of small **global** height. Consider each polar component $B$ outside the support of $E$. Let $v$ be the vector of orders of the torus coordinates there. It is nonzero since the logarithmic wedge has nonzero residue. If any $u_i$ has nonzero order there, the contribution of $B$ is already small, by the heights of zeros and poles of $u_i$. Otherwise $v$ is a free direction. In a local parameter $s$ of $B$, $D_v$ acts as $s\partial_s$ on the associated graded ring. Indeed its logarithmic pairings with $d\log y_i$ equal $v_i$, those of the normal logarithmic vector along $B$, and these differentials form a basis there. For pole order $l$ include the factors
$$
 (D_v+1)\cdots(D_v+l).
$$
Applying the highest shift first reduces the pole order one step at a time. All factors commute and preserve the other pole bounds off $E$. Hence the poles of $Tf$ are supported on $E$ and the zeros and poles of the small $u_i$. This proves the global assertion, also if the product is empty.

If $Tf$ is transcendental over $\mathbb Q(u)$, enlarge $u$ as above and restart. Otherwise work backwards one factor at a time. Suppose $(D_v+j)g$ is already Laurent in fractional powers of $z$ over the relative algebraic closure of $\mathbb Q(u)$, with fixed finite support. Annihilate that sum by a polynomial in $D_v$ whose roots are the finitely many rational weights of the terms. Thus $g$ satisfies a split constant-coefficient homogeneous Euler equation. Its generalized eigenspaces reduce to eigenspaces. In fact if $(D_v-\lambda)h=h_0\ne0$ with $D_v h_0=\lambda h_0$, then $D_v(h/h_0)=1$. In coordinates with $D_v=c w\partial_w$ this is impossible by taking the normalized field trace to the rational function field and comparing constant Laurent coefficients at $w=0$. Polynomial projections in $D_v$ therefore write $g$ as a sum of eigenfunctions, all with small pole counts outside $S$ by the derivative argument on the original model.

Each eigenfunction of weight $\lambda$ divided by $w^{\lambda/c}$ is algebraic over the remaining coordinates. Indeed it is killed by $D_v$, so the coefficients of its monic minimal polynomial over the rational function field are killed too, by differentiation and minimality. It still has small pole count outside $S$ since the removed power is a unit. Apply induction to its image over the remaining coordinates, adjoining only the indicated root of $w$ before projection. This proves the Laurent assertion or discovers another small character. In the latter case restart on the original problem with the enlarged small lattice. Rank can increase only finitely often, and between increases both the number of operators to unwind and the lower-dimensional inductions are finite. Algebraic coefficients of Laurent representations are needed only to identify the finite sets of weights. They do not require a Vojta application on a cover adjoining those coefficients. Effectivity of algebraic tests here also follows by elimination, or by enumerating polynomial identities in finite extensions for the indicated representations once existence is known.

Finally apply this assertion to the integer $b$. Evaluate the finite Laurent sum, clearing denominators in the exponents by choosing a fixed positive root $a^{1/q}$. Combine equal powers. The coefficients lie in bounded degree and have small height. If the gap between the lowest two exponents is small compared with the sum of the coefficient heights plus 1, merge them into a single term, absorbing the difference of powers into its coefficient. Otherwise the lowest term determines the 2-adic valuation, since at any place over 2 coefficient valuations are bounded by degree times height in base 2. Integrality forces that lowest exponent to be bounded below by a negative small quantity. Repeat at the highest end with 3 to obtain a small upper bound, merging there if necessary. Equivalently perform all close merges at both ends before the two tests, deleting zero coefficients and repeating. Each merge increases the total height budget by at most a fixed factor and reduces the number of terms. A single term satisfies both tests. All surviving terms have small height, proving the lemma.

## Scope

The fixed-pattern theorem only controls compression into a bounded number of periodic pieces. For any fixed $k,P$ it implies that, effectively far out, even the last half of a prefix cannot have such a description. It gives no bound on how many pieces are needed at a numerical horizon unless one actually evaluates the constants. There is no deduction of odd density from this fact alone. An irregular sequence can have odd density $3/4$ while satisfying all such eventual qualitative restrictions. No first failure has been ruled out by this argument beyond existing computations.
