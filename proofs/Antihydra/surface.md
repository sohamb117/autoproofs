# Excluding endpoint formulas involving the first cut

This research argument assumes the rational-point case of [Theorem A of the December Vojta manuscript](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L239-L251). I have not audited its proof. The [pair escape lemma](pair_escape.md) and the algebraic-limit argument in [internal cuts](internal_cuts.md) use the classical [p-adic Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1). All heights and logs are binary.

## Results

Write $a=2/3$, $b=\log 3$, $\alpha=b-1$, $d_0=7$, $2d_{l+1}=3d_l+w_l$, $w_l=d_l\bmod 2$, $U_l=a^l d_l$. Take $0<i<j<N$ with $w_i=w_j=1$. Put
$$
 X=U_i,\quad Y=U_j,\quad Z=U_N,\quad B=Y-X,\quad C=Z-Y .
$$

**Rational endpoint theorem.** For every fixed rational function $R(X,Y)$ over the rationals regular at $(0,0)$ and every $\delta>0$, the equality
$$
 Z=R(X,Y)
$$
is impossible once $i$ is sufficiently large with $i\le(1/b-\delta)N$. This includes every polynomial and allows arbitrary degree. The estimate includes $j=2i$ and does not require $j$ to follow a one. The threshold can depend on the function. The restriction on $i$ matters since, for instance, when $j=i+1,N=i+2$ the two single digits give $C=aB$.

We first prove a result for algebraic surfaces which has no cut restriction except $i\to\infty$. Fix a rational slope $t=s/q>b$ in lowest terms and an integer $k\ge1$. Let
$$
 F(X,B,C)=\sum_{l=0}^k A_l(X,B) B^{m_l}C^l,\qquad
 m_k=0,\qquad m_l\ge t(k-l)
$$
with nonnegative integer exponents and rational polynomial coefficients. Require $A_k(0,0)\ne0$ and require the residual polynomial
$$
 P(T)=\sum_{m_l=t(k-l)} A_l(0,0)T^l
$$
to have simple roots, all nonzero. Then **$F(X,B,C)=0$ is impossible for all sufficiently large $i$**. Examples include $C^3=B^5(1+X)$ and $C=B^2(1+X)/(1-X)^{37}$. The second example illustrates the absence of any multiplicity condition on denominator roots.

## 1. A height estimate for a differential

Suppose an infinite countersequence to the surface assertion exists with $i\to\infty$. Restrict to an irreducible surface component containing infinitely many samples. Projection to $(X,B)$ is dominant by pair escape, which also ensures that the samples eventually avoid every fixed proper closed subset of this component. Indeed the closure of the projection of a lower-dimensional subset has dimension at most one. This also rules out non-geometrically-integral components by conjugation. The field extension over $\mathbb Q(X,B)$ is finite separable. Use partial differentiation with $B$ held fixed and denote $\partial Z/\partial X$ by $Z_X$.

Let $I,J,K$ be one plus the last one before $i,j,N$ respectively. The denominators of $X,B,C$ are $3^I,3^J,3^K$ by the unique last digit in each sum. Further,
$$
 I\le i<J\le j<K\le N,\quad v_2(B)=i,\quad v_2(C)=j,\quad v_2(Z)\ge N,
 \quad a^i/3\le B\le a^i,\quad a^j/3\le C\le a^j.
$$
We will prove, provided $v_2(Z_X)=O(1)$ at the samples,
$$
 N+\sum_{p>3} e_p\log p\le bJ+o(N), \tag{1}
$$
where $e_p=v_p(B)$ at primes dividing $B$ and $A_k(X,0)$, and zero elsewhere. Valuations of a polynomial value here are for any one fixed primitive integral scaling. At a fixed finite set of bad primes above 3 we may take $e_p=v_p(B)$ even without the second condition.

On a smooth projective resolution of the surface resolve the maps $X,B,Z$ to the projective line. Use reduced normal crossings boundary $D$ containing their zeros and poles and the zeros and poles of $L(X)$, where $L$ is the squarefree part of $A_k(X,0)$, or 1 for a constant. Add the fibers $X=c$ for all geometric roots $c$ of $L$, as a Galois-stable union. Take $S$ containing infinity, 2, 3 and the finitely many bad primes for the model, factors, and field of definition of the roots. We may enlarge it by any fixed finite set. The ample height on the resolution is $O(N)$ on a dense open by its rational inverse map. Thus Vojta and genericity imply
$$
 h_{K+D}-N^{(1)}_S(D)\le o(N).
$$
In this display $K$ in $K+D$ means the canonical divisor. Evaluate the height with the rational section $\omega=dX\wedge dB$ of the logarithmic canonical bundle, summing negative logs of its local norms. This section is nonzero by dominance. All logarithmic wedges below have bounded norms at each fixed place and integral norms at good places, because $d\log$ of a rational function supported on the boundary is regular as a log form. This works also over the fixed splitting field with absolute values extending those on the rationals.

* At 2 use $\omega=B Z\,d\log Z\wedge d\log B/Z_X$. The contribution is at least $i+N-O(1)$.
* At 3 use $\omega=XB\,d\log X\wedge d\log B$, giving at least $-b(I+J)-O(1)$.
* At infinity the same identity gives at least $\alpha i-O(1)$. At each other prime in $S$ it gives at least $v_p(B)\log p-O(1)$.
* At a good prime $p$, both $X,B$ are integral, so their differentials are regular near the reduction, using the resolved maps. The ordinary top form $\omega$ acquires at least one factor of the boundary equation as a log section at every contact. Its contribution therefore pays the truncated count even if the contact is with an unrelated boundary component.
* If also $e_p>0$, the reduction of $X$ meets a root $c$ of $L$. At a place over $p$ in the splitting field, $v_p(X-c)\ge1$ because the prime is unramified and the factors have good reduction. The identity $\omega=(X-c)B\,d\log(X-c)\wedge d\log B$ gives at least $(1+e_p)\log p$ before the truncated count. The bound on this rational section can be checked in a single extension of the absolute value. Repeated roots of the original coefficient cost nothing extra.

Combining these estimates gives $N+b(i-I)+\sum e_p\log p\le bJ+o(N)$, proving (1).

## 2. Why the derivative and the prime savings suffice

Work over an extension at 2 and write $u^q=B$, $T=C/u^s$. Divide $F$ by $u^{sk}$. The resulting polynomial in $T$ has coefficients $A_l(X,B)u^{q m_l-s(k-l)}$ tending 2-adically to those of $P$. Since the leading and constant coefficients have nonzero limits, $v_2(T)=O(1)$ by dominance of the extreme terms. The derivative in $T$ has bounded valuation as well, by the nonzero discriminant or the resultant identity. Differentiation in $X$ with $B,u$ held fixed therefore gives $v_2(T_X)$ bounded below. Consequently $j=ti+O(1)$ and $Z_X=1+u^s T_X$ is a 2-adic unit eventually. This proves the hypothesis of (1).

Consider $W=C^q/B^s$. Its real size is bounded above and below away from zero since $j=ti+O(1)$. Its 2-adic valuation is bounded, and $v_3(W)=sJ-qK$. For $p>3$ outside $S$ with $v_p(B)>0$ and $A_k(X,0)$ a unit, the normalized polynomial above has integral coefficients and unit leading term. Thus $T$ is integral there, so $v_p(W)\ge0$. Primes with $v_p(B)=0$ give the same conclusion directly. At the remaining primes above 3 the pole order is at most $s e_p$ by integrality of $C$. The product formula now gives
$$
 b(sJ-qK)\le s\sum_{p>3}e_p\log p+O(1).
$$
Combining with (1) yields $N\le bK/t+o(N)\le (b/t)N+o(N)$, impossible. This is the step where the extra gain at a denominator root is essential.

## 3. From high slopes to every regular rational formula

First dispose of an algebraic real limit $\kappa=\lim U_l$. Suppose a fixed relation holds on a sequence with $i/N\le 1/b-\delta$. Pass to limiting weights $(r_1,r_2,1)$ for $(i,j,N)/N$. By the [algebraic-limit argument in sections 3 of internal cuts](internal_cuts.md), on a subsequence the space of eventual polynomial relations through the chosen degree is invariant under the sum of the partial derivatives in each group of equal positive weights. This follows by interpolation in the weights in the displayed commutator argument there, which does not need the separation condition until its final valuation test. The argument applies since the coordinates have denominators powers of three, $v_2(U_l)\ge l$, $|U_l|_3\le3^l$ and $|U_l-\kappa|\le a^l$.

If $r_2<1$, differentiation in $Z$ alone preserves relations. Differentiating a nonzero relation its degree in $Z$ times gives a nonzero relation in $X,Y$, impossible by pair escape. If $r_2=1$ and $r_1>0$, use differentiation in $X$ and pair escape for $Y,Z$. Finally $r_2=1,r_1=0$ is excluded by the [interior separation test](internal_cuts.md) since $i\to\infty$ and $j/i\to\infty$. Thus in the algebraic-limit case even arbitrary fixed surfaces are excluded in this range.

For transcendental $\kappa$, write $C=R(X,X+B)-X-B$. If this is identically zero it contradicts positivity. Its denominator can be taken nonzero at the origin. Along $B=0$ the denominator then restricts to a nonzero polynomial and does not vanish at $\kappa$. The numerator vanishes at $(\kappa,0)$ and hence is divisible by $B$. Write
$$
 C=B^s H(X,B)/L_0(X,B),\qquad s\ge1
$$
with $H(X,0)$ a nonzero polynomial and $L_0(0,0)\ne0$. At infinity the quotient tends to a finite nonzero limit, so $j=si+O(1)$. At 2 this forces $H(0,0)\ne0$, since the denominator tends to a nonzero value. For $s\ge2$ apply the surface assertion with $k=q=1$. For $s=1$ we still have $Z_X=1+B\partial_X(H/L_0)$ a 2-adic unit. Equation (1) with the nonnegative savings discarded gives $N\le bJ+o(N)\le bi+o(N)$, contradicting the cutoff. This proves the rational endpoint theorem.

## Checks and remaining gap

[The checker](check_surface.py) verifies the valuation and product bounds on 10,341 orbit triples, the denominator-root inequality on 8,240 synthetic contacts including multiplicity 37, and the derivative identity on 12 points of a cubic cover. These do not test Vojta or its geometric application. The estimates do not exclude general rational functions singular at the origin, arbitrary algebraic surfaces, or a changing exceptional equation. In particular the argument does not establish survival.

## Removing the horizon restriction for separated cuts

In fact every fixed rational endpoint function regular at the origin admits a constant $M_R$ such that
$$
 Z=R(X,Y)\quad\Longrightarrow\quad \min(i,j-i)\le M_R .
$$
To see this, suppose both quantities tend to infinity. For transcendental limit the proof in section 3 already works, since $s=1$ would force $j-i=O(1)$. For algebraic limit the only case missing from that proof is $r_1=r_2=1$. In this case the same commutator argument gives invariance under $\partial_X+\partial_Y+\partial_Z$ in the three original coordinates. In coordinates $X,B,C$ this differentiates only the first coordinate.

Take the reduced defining polynomial of the rational graph. Every polynomial relation along the sequence is a multiple of this polynomial, by pair escape for $X,Y$ and Gauss's lemma. Its derivative in the first coordinate at fixed $B,C$ has strictly smaller total degree if nonzero, so must be identically zero. Thus $C$ is a rational function of $B$ alone. This nonzero function tends to zero at $B=0$ and has an integer order $s\ge1$ there. The real size bounds give $j=si+O(1)$, which is incompatible with both $j/i\to1$ and $j-i\to\infty$. This completes the argument.

In particular a fixed polynomial exceptional equation linear in the endpoint with leading coefficient nonzero at the origin cannot persist along any sequence of separated first and second cuts. No separation of the endpoint from the second cut is required.
