# A conditional effective cutoff for two source rows

Research draft. I assume [Theorem A, effective truncated Vojta inequality, in the reported December manuscript](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L239-L271). I have not independently verified that theorem. The argument here uses its effective exceptional-set conclusion, not just the finiteness of the number of exceptional scales. It is independent of the small-height argument in the earlier notes.

**Claim.** Assuming Theorem A, one can compute a number $m_0$ such that for every $m>m_0$ the first $4m$ parity digits of Antihydra, written as four consecutive rows of length $m$, have rational rank at least three modulo the constant row. In particular those four rows cannot be constructed from just two arbitrary length-$m$ words and their complements. More generally, for any fixed $q\ge4$ there is an effective cutoff excluding rank at most two for $q$ rows. The four-row cutoff itself works simultaneously for all $q\ge4$.

The corresponding noneffective result was in [the block argument](reuse.md). [The interval bound](scales.md) counts exceptional dyadic scales. Here effectivity means an algorithm under the stated hypothesis. I did not evaluate the output or obtain a feasible running time.

## Arithmetic lemma

Write $a=2/3$, $y=a^m$. Take at most two quantities $t_i\in[-1,1]$ with $3^{l_i}t_i$ integral and $0\le l_i\le C m$ for fixed $C$. Set $t_0=1$ and let
$$
 F=\sum_{i=0}^k c_i(y)t_i,\qquad k\le2,
$$
for fixed rational functions over $\mathbb Q$. Require $|F|_\infty\ge c>0$ with $c$ fixed rational. For every rational $\eta>0$, the proposed effective bound is
$$
 v_2(F)\ln 2\le (\sum_i l_i)\ln3+\eta m+O_{c,C,\eta,c_i}(1). \tag{1}
$$
Here the sum omits index zero. A zero value of some $t_i$ can be handled by deleting it. All assertions are on points where the formula is defined.

### Descent and the field of constants relative to $y$

Use induction on irreducible closed varieties $V$ in the coordinates $y,t_i$ over $\mathbb Q$. It suffices to prove (1) on an effective dense open, recursively treating the proper remainder. A constant $y$ bounds $m$ effectively, and then there are finitely many rational candidates by the denominator bound. If a variety is not geometrically integral, its rational points lie on the intersections of the conjugate components, which can be treated in lower dimension. We may thus take $y$ nonconstant. Write $K=\mathbb Q(V)$ and $L$ for the relative algebraic closure of $\mathbb Q(y)$ in $K$, a finite extension of $\mathbb Q(y)$. Put $r=\mathrm{trdeg}_{L}K$. Thus $0\le r\le2$.

On the smooth complete curve with field $L$, let $D_y$ be the reduced set of zeros and poles of $y$. Its points coming from our rational points of $V$ are rational and have zero boundary count outside finitely many fixed places: $y$ is a unit outside 2 and 3. Work off indeterminacies. If $2g-2+\deg D_y>0$, apply Theorem A on this curve with $A=K_{\rm curve}+D_y$ and tolerance $1/2$. The resulting height bound off the finite exceptional set, plus the exceptional points themselves, bounds $h(y)$ effectively by comparison with an ample divisor. Thus $m$ is bounded. The remaining case has genus zero and exactly two boundary points, one zero and one pole, both rational since unique. Choosing a rational parameter $z$ gives
$$
 L=\mathbb Q(z),\qquad y=\lambda z^e,\qquad e\ge1.
$$
At the rational points $z$ tends to zero both at infinity and at 2 as $m$ increases. Consequently any fixed nonzero $B\in L$ with order at zero at most zero satisfies $v_2(B)\le O_B(1)$ for sufficiently large $m$, effectively. This uses the leading terms of the numerator and denominator. Order strictly positive forces $|B|_\infty\to0$ effectively. This matching of places is where the exact powers of $2/3$ enter.

Choose a basis $f_0=1,f_1,\ldots,f_s$ from the $t_i$ for their $L$-span. Write $F=\sum B_i f_i$, $B_i\in L$. At least one $B_j$ must have order at zero at most zero, or all sufficiently large points violate the real lower bound. Fix such a $j$. At the place 2 we will use the list $g$ obtained by replacing $f_j$ by $F$. The change of basis has determinant $B_j$ with $v_2(B_j)$ bounded above. The case $r=0$ is finished: $F\in L$ itself has order at most zero, bounding $v_2(F)$. Otherwise $(r,s)$ is one of $(1,1),(1,2),(2,2)$.

### A section that transforms by the determinant

Resolve a smooth projective model $Z$ carrying morphisms to the projective lines for $y$, all $f_i$ and $F$. Take as reduced normal crossings boundary $D$ the union of their zero and pole supports, using a log resolution. Put $P=K_Z+D$ and $\omega=d\log y$. We use a rational section $W(f)$ of $P^{\otimes h}$, with $h=1$ if $s=r$ and $h=3$ if $(r,s)=(1,2)$. It satisfies
$$
 W(g)=B_j W(f),\qquad W(f)\ne0 .
$$

* For $s=r$ take $\omega$ wedged with $\sum_{i=0}^r (-1)^i f_i\,df_0\wedge\cdots\widehat{df_i}\cdots\wedge df_r$. The $f_i$ after the constant are a transcendence basis over $L$, since all the $t_i$ are in their linear span together with 1. Differentials of coefficients from $L$ wedge to zero with $\omega$ by separability.
* For $(r,s)=(1,2)$ the model is a surface. In a local logarithmic volume frame $\tau$ of $P$, set $\partial u=(\omega\wedge du)/\tau$. Take
$$
 W(f)=\det(\partial^i f_j)_{0\le i,j\le2}\,\tau^{\otimes3}.
$$
Replacing $\tau$ by $u\tau$ scales the derivative by $u^{-1}$ and the second derivative by $u^{-2}$ up to a multiple of the first derivative. This gives a well-defined rational section. The derivation kills $L$ and its kernel in $K$ equals $L$ by separability and transcendence degree one. The determinant is nonzero: if it vanished, $\partial f_2/\partial f_1$ would be constant for this derivation, giving a linear dependence over $L$. The change-of-basis law follows because it kills the $B_i$.

### Local accounting

Fix continuous adelic norms on $P$, coming from integral models outside a finite set $S$ containing 2, 3 and infinity and all bad places. Work off the zeros and poles of the section. At a place $v\in S$, for either list $u=f,g$,
$$
 \|W(u)(x)\|_v\le C_v\prod_i |u_i(x)|_v . \tag{2}
$$
Indeed divide by the product of the entries. In the top-wedge case only logarithmic differentials remain. In the surface case $\partial$ is a regular logarithmic vector field since $\omega$ is logarithmic. Each $\partial u_i/u_i$ and $\partial^2 u_i/u_i$ is regular in a local log frame, since each $u_i$ is a monomial in boundary parameters times a unit. Thus the quotient is a regular section everywhere. The constants follow from the projective bounds for fixed sections.

At $v\notin S$ the functions $f_i$ have integral values and $y$ is a unit. Reduction cannot meet their poles or the zeros and poles of $y$. The important stronger estimate is
$$
 \ln\|W(f)(x)\|_p\le -h\ln p\ \text{if reduction meets } D,
 \qquad \ln\|W(f)(x)\|_p\le0\ \text{otherwise}. \tag{3}
$$
To see the multiplicity $h$, on the open where the $f_i$ are regular and $y$ invertible the same section is regular in the **ordinary** canonical power $K_Z^{\otimes h}$. In the surface case use an ordinary volume frame there and the same frame-change identity. Passing to $P^{\otimes h}$ multiplies the local coefficient by the $h$-th power of a local equation of $D$. This works even at a component coming from $F$ rather than from an $f_i$. All the identities spread out outside finitely many bad primes. Without this order of vanishing, the truncated counting term could be too large.

Now apply (2) with $g$ at 2 and $f$ elsewhere in $S$. The entries of $f$ have 2-adic norm at most 1, real magnitude at most 1 and 3-adic norm at most $3^{l_i}$ for their original indices. Thus
$$
 \sum_{v\in S}\ln\|W(f)(x)\|_v
 \le \sum_i l_i\ln 3 - v_2(F)\ln2+O(1).
$$
Since the global sum over all places is $-h\,h_P(x)$, (3) gives
$$
 v_2(F)\ln2\le\sum_i l_i\ln3+h(h_P(x)-N_S^{(1)}(D,x))+O(1).
$$
Theorem A bounds the last difference by an arbitrarily small multiple of an ample height plus a constant off an effective proper subset. An ample height on this fixed resolution is at most $C' m+O(1)$ on an effective dense open, using a rational inverse to the original coordinates, $h(y)=m\ln3$ and $h(t_i)\le l_i\ln3$. Choose the tolerance below $\eta/(h C')$. Descend on the excluded sets by dimension to obtain (1).

### Effectivity conventions

All fixed geometric steps can be specified by equations. One can obtain the relative curve by the finite part of the Stein factorization of the resolved map to the $y$-line, or enumerate finite subfields with a geometrically integral generic fiber and verify the identities by elimination. On a genus-zero curve the parameter with the prescribed zero and pole can be found by rational function enumeration. Height comparisons use polynomial presentations of rational maps on affine charts. In the curve case a high multiple of the ample divisor minus the polar divisor of $y$ has a nonzero section by Riemann–Roch. Fixed section norm bounds can be found using trivializing affine covers of projective models, polynomial identities clearing local denominators and a finite enlargement of $S$ to spread out the identities. The claim is conditional on the stated effective theorem and the argument requires independent checking. No numerical $m_0$ is claimed here.

## Applying the lemma to the orbit

For a word $W$ put $T(W)=\sum W_i a^i/3$. Split the first $4m$ bits into $W_0,\ldots,W_3$. Suppose their rational rank modulo the constant vectors is at most two. Pick at most two basis rows in the quotient. Then all the $T(W_j)$ are rational linear combinations of the basis values and $1-y$, the value for the all-ones row. Only finitely many coefficients occur by taking minors of binary matrices with at most three columns. With $t_i$ the basis values and $l_i=m$, apply (1) to
$$
 F=7+\sum_{j=0}^3 y^jT(W_j)=a^{4m}d_{4m}.
$$
The real lower bound is 7 and the valuation is at least $4m$. Taking $\eta=1/4$ gives $4m\ln2\le2m\ln3+m/4+O(1)$, impossible above an effective cutoff since $4\ln2-2\ln3>1/4$.

The same calculation permits a prefix beginning at a **fixed** shifted input $d\ge1$, replacing 7 by $d$. The cutoff then depends on $d$, as required by the adversarial multiplier examples. A rank-three or rank-four arrangement can have one-third or fewer marked positions. This does not yet prove survival.

## Extension to more rows and the first remaining exceptional case

Keep the hypotheses on $F$ but allow any fixed $k$. The same descent proves (1) unless it encounters an exceptional variety with $2\le r<s$. Even some of those varieties can be handled. Here are the details, including a test for which ones remain when $k=3$.

For $r=s$ the wedge is unchanged. For $r=1$ use the rows of derivatives of orders $0,\ldots,s$ and $h=s(s+1)/2$. The frame change is triangular with diagonal $1,u^{-1},\ldots,u^{-s}$. Nonvanishing follows inductively. Divide all the entries by the first, which divides the Wronskian by its $(s+1)$-st power by triangular row operations. Expand on the new constant column. The derivatives of the remaining ratios are linearly independent over the constants, since a dependence would integrate to a dependence of the original functions. Regularity at the boundary follows by iterating the logarithmic derivation on a monomial times a unit.

### One nonlinear equation over the base

Suppose $s=r+1$ with $r\ge 2$. At the generic point choose any basis $V_1,\ldots,V_r$ of the vector fields killing $y$, and a field $U$ with $\omega(U)=1$. For a row of functions $f$ form the $r$ by $r$ matrix
$$
 H_{ij}(f)=\det\begin{pmatrix}f\\V_1 f\\\vdots\\V_r f\\V_i V_j f\end{pmatrix}.
$$
The bracket $[V_i,V_j]$ is tangent to $y$, hence $H$ is symmetric. Let $\sigma$ be the volume form taking value one on $(U,V_1,\ldots,V_r)$. Define
$$
 W(f)=\det H(f)\,\sigma^{\otimes(r+2)}.
$$
Changing the tangent basis by a matrix $M$ changes $H$ to $(\det M)MHM^t$ since the derivatives of $M$ only contribute linear combinations of existing rows. The volume factor cancels the resulting $(\det M)^{r+2}$. Changing $U$ by a tangent field has no effect. A change of columns over $L$ multiplies each entry of $H$ by the determinant of that change. In particular $W(g)=B_j^r W(f)$.

Suppose $\det H(f)\ne0$. We verify regularity without assuming that the map to the $y$-line is smooth. At any prime divisor take a local frame $D_0,\ldots,D_r$ of the logarithmic tangent bundle and write $a_i=\omega(D_i)$. Reorder so that $a_0$ has least vanishing order. Use
$$
 U=D_0/a_0,\qquad V_i=D_i-(a_i/a_0)D_0.
$$
The $V_i$ are regular logarithmic fields near the generic point of the divisor, and $\sigma=a_0\tau$ for the dual volume $\tau$. Thus for $u=f,g$,
$$
 W(u)/(\prod_i u_i)^r
$$
is regular as a logarithmic canonical power. Indeed, divide each determinant column by its corresponding function. The resulting first and second logarithmic derivative ratios are regular. Checking prime divisors suffices on a smooth variety. On the open where $y$ is invertible and $f_i$ are regular, the same construction with ordinary tangent fields gives ordinary regularity of $W(f)$ without any division by the $f_i$.

Now (2) holds with the product raised to $r$, and (3) with $h=r+2$. After dividing the product formula inequality by $r$ one gets
$$
 v_2(F)\ln2\le\sum_i l_i\ln3+\frac{r+2}{r}(h_P-N_S^{(1)})+O(1).
$$
The same use of Theorem A and descent applies. This is a test on each component encountered, not a claim that all components pass.

For $k=3$ the only case left by these constructions is $r=2,s=3$ with identically singular $H$. In coordinates $f=(1,x,t,\phi)$ over $L$ with $x,t$ algebraically independent, $H$ is the ordinary Hessian of $\phi$ for the two coordinate derivations extended by separability. For example $\phi=x^2+t^2$ passes, whereas $\phi=x^2$ fails although the four entries are linearly independent. The latter example only demonstrates a limitation of the argument. There is no claim it occurs in the orbit.

For five rows the valuation margin $5\ln2-3\ln3=\ln(32/27)$ is exactly the logarithm of the cube of the proposed critical weight threshold per digit. This identity follows from the two denominators and does not link rank to the number of ones. If there are arbitrarily large five-row prefixes of rank at most three, then apart from an effective finite range their basis values and $y$ must lie in a computable finite union of the unresolved hypersurfaces above, conditional on Theorem A. Lower-dimensional proper subvarieties of those hypersurfaces have relative dimension at most one when $y$ varies, so can be treated if independently identified.

### Checks

[Exact test script](check_effective.py) uses SymPy. For $d=7,21$ and $1\le m\le1024$ the only four-row ranks below three occur at $m=1,2,3$, with ranks $0,1,2$. It also checks the long even-tail construction for $1\le m\le100$, a variable frame change for a third-order Wronskian, and a variable change of tangent frame and columns for a nonsingular quadratic surface, with a cylinder as a negative control. These checks do not verify Theorem A or the general proof.
