# Fixed ratios and an exact interpolation threshold on the linear family

This is an asymptotic, conditional reduction for the shifted orbit from 7. The construction and degree computation are elementary. The height estimate on a linear family uses [Theorem A of the reported Vojta manuscript, lines 239–277](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex). I have not audited its proof. All logs are binary.

## Result

Suppose a first failure occurs at sufficiently large $n$. Write $\ell=\log n$,
$$
 m=\lfloor n^{.07}\rfloor,\quad b=\lfloor.58\ell\rfloor,\quad K=2^b.
$$
There is a projective linear space $L\simeq\mathbb P^m$ in a signed sum hyperplane with $q$ positive slots and one negative slot, $q<.993n/\ell$. On $L$ there is a set of $K^m$ distinct projective lists with these properties.

* Every list uses the same endpoint and the original one-copy convention, with only transfers to the immediate left. All but $o(q)$ of the positive slots belong to repeated proportionality classes. **The actual ratios are identities on $L$**, so an equation expressing one of them cannot cut out a proper exception there.
* After primitive normalization, on every grid point
$$
 H_*>2^{.0009n}q!R_*^{1.01}.
$$
* The least degree of a homogeneous polynomial nonzero on $L$ as a polynomial, but vanishing on this grid, is **exactly $K$**. This is $\Theta(m^{58/7})$, independent of the number of masks in the grid's other directions.
* Under Theorem A, there is a proper closed subset of $L$ off which $H_*\le R_*^{1.01}$ for rational points with all entries nonzero. Thus any such exception must contain the entire grid. No equation of degree below $K$ can cut out even a proper superset of the grid inside $L$.

This trades the larger degree in [sparse_masks.md](sparse_masks.md) for a degree measured **on the smaller space after fixing ratios**. The earlier construction's interpolation statement in all $q$ slots does not hold on this one linear space.

## 1. Periodically shared choices

Use the identity
$$
 H=6\cdot3^{J+1}+\sum_{i=0}^J(1+w_i)2^i3^{J-i}+2^{J+1}=2^nv ,
 \qquad v<8(3/2)^n
$$
with $w_i$ the shifted parities, $J$ the last one before $n$. Starting at the right cut complete blocks immediately on reaching cost $W=.925\ell$ with digit cost $a+w_i$, $a=\log(3/2)$. Leave the shorter remainder and the initial term in group zero. Number complete blocks $1,\ldots,q-1$ from the left, with starts $s_j$ and lengths $l_j$. Attach the terminal correction to the last. As in [the earlier dictionary proof](sparse_masks.md), each complete length lies between $.583\ell$ and $1.6\ell$ eventually, and $q=\Theta(n/\ell)$ with $q<.993n/\ell$. Indeed the total cost lies between $(n-1)/3$ and $.9183 n$, and each complete cost is below $W+\log 3$.

Give each block a phase $p_j=1+((j-1)\bmod m)$. For each phase independently choose
$$
 t_p\in\mathcal T=\left\{\sum_{i=0}^{b-1} e_i2^i3^{b-1-i}:e_i\in\{0,1\}\right\}.
$$
All $K$ sums differ by the first differing digit at 2. The same mask is used at every block of its phase. Send each selected seed copy among the first $b$ digits one group left. This never touches the last digit of a complete block. All groups remain positive and have span below $2.2\ell$.

Let $A_j$ be the original group totals and $B_j=2^{s_j}3^{J-s_j-b+1}$ for $j\ge1$. In projective coordinates $[z:t_1:\cdots:t_m]$ put $T_j=B_j t_{p_j}$ and $T_0=T_q=0$. The signed list consists of the forms
$$
 X_j=A_jz-T_j+T_{j+1}\quad(0\le j<q),\qquad X_q=-Hz .
$$
Their sum is identically zero. One recovers $z$ from $X_q$, and every $T_j$ from the initial partial sums. Every phase occurs. Thus the list map is a linear embedding. The grid takes $z=1$. The coordinate $X_0$ exceeds half the total on the grid.

## 2. Counting proportional forms and radical cost

Except for the first and last entries, the forms $X_j/(2^{s_j}3^{J-s_j})$ depend only on the word of block $j$ and its phase. Indeed $B_{j+1}/B_j=(2/3)^{l_j}$ and the next phase is determined. No part of the next word is needed. For a fixed length the number of possible words is at most $2^{W+\log 3}$ by assigning each bit independently probability $1/3$ for a one. Each such word has probability above $2^{-W-\log 3}$. Thus at most $O(\ell n^{.995})=o(q)$ different normalized linear forms occur. Equal labels give proportionalities with ratio $(2/3)^{s_i-s_j}$ identically on $L$, even away from the grid.

At a fixed grid point each label costs $O(\ell)$ bits of log radical apart from 2 and 3 by the span bound. The same individual bound applies to the first and last groups. This counts the labels separately at each grid point, without multiplying by the number of masks. The common gcd has log $O(\ell)$ since it is prime to 3 by the last coefficient 4 and divides the short first group. Hence
$$
 \log R_*\le\log v+O(\ell^2 n^{.995}),\qquad
 \log H_*\ge n+\log v-O(\ell).
$$
Subtracting $1.01\log R_*+\log(q!)$ leaves at least $(1-.00585-.993-o(1))n>.0009n$ eventually.

The exact degree assertion follows by setting $z=1$ and interpolating one variable at a time on $\mathcal T^m$. Any polynomial of total degree below $K$ vanishing there is zero. Conversely $\prod_{c\in\mathcal T}(t_1-cz)$ has degree $K$ and is nonzero on the parameter space. The inverse linear coordinates extend to the ambient space by linear algebra.

## 3. A logarithmic height lemma for linear forms

Let $f_1,\ldots,f_s$ be nonzero rational linear forms spanning the dual of $\mathbb Q^{m+1}$ with $m\ge1$. Assume $\sum f_i=0$ identically, and no nonempty proper subsum is identically zero. Under Theorem A, for every $\epsilon>0$ off a proper closed subset the primitive list at a rational point satisfies
$$
 H_*\le R_*^{1+\epsilon}.
$$
Constants and the exceptional set may depend on the full system of forms. The periodic family meets the subsum condition because at a positive grid point the only negative entry is the negative total.

Here is a direct construction of the needed sections. Normalize by $f_1$ on the complement of the hyperplanes. Build a chain of spans, starting with $f_1$. At each stage with current span $V$ proper, partition the forms into those inside $V$ and the rest. The sum of the rest belongs to $V$ and is nonzero by the subsum condition. Among relations of the rest modulo $V$ some minimal-support relation has nonzero lift to $V$: arbitrary relations are linear combinations of minimal-support ones by eliminating one coefficient at a time. Rescale the forms in such a relation by its nonzero rational coefficients, calling them $y_1,\ldots,y_{r+1}$, normalized as usual by $f_1$. Their sum $B$ is a nonzero old linear combination and the first $r$ are independent modulo the old span. Enlarge $V$ by these $r$ directions.

Inductively maintain a nonzero top differential $\omega$ on the old affine coordinates such that each old normalized linear combination times $\omega$ is a linear combination of wedges of logarithmic differentials of rational functions, regular on the hyperplane complement. Start with the constant 1. Use
$$
 \omega'=\omega\wedge\bigwedge_{i=1}^r d\log(y_i/y_{r+1})
 =\frac{B}{y_{r+1}}\,\omega\wedge\bigwedge_{i=1}^r d\log y_i .
$$
The equality follows by the rank-one determinant formula since $dy_{r+1}=dB-\sum dy_i$ and $dB$ wedges to zero. Old combinations retain the desired property by the first formula. For $y_{r+1}\omega'$ use the second formula and the inductive assertion for $B\omega$. For $y_i\omega'$ replace $d\log y_i$ in the second wedge by $d\log y_{r+1}$, multiplying by $-y_i/y_{r+1}$, and use $B\omega$ with a minus sign. This proves the induction. The equality is in the function field and needs no restriction $B\ne0$ at evaluated points.

Resolve the hyperplane boundary on projective space, preserving its open complement. Each resulting top form $(f_i/f_1)\omega$ has at worst simple poles along the reduced normal crossings boundary $D$: at a generic boundary divisor at most one $d\log$ of a uniformizer contributes to an exterior product. There are no poles on the open complement. Thus these are sections of $K_X+D$ realizing the original linear map up to a common factor. As in [the table argument](table_forms.md), $K_X+D-A$ is effective for $A$ the pullback of $\mathcal O(1)$ under the list map, which is big. Consequently $h_{K_X+D}\ge h_A-O(1)$ off a proper closed set. Outside finitely many primes the open embedding and resolution spread out, so a locally primitive list of units reduces off the boundary. The truncated count is at most $\log R_*+O(1)$.

Apply the reported theorem over $\mathbb Q$ with rational $0<\eta<\epsilon/(1+\epsilon)$, taking the allowed prescribed additive constant sufficiently negative to absorb the fixed errors. This gives $(1-\eta)\log H_*\le\log R_*$ away from a proper closed set. The argument is qualitative in the coefficients, even though the cited theorem also has an effective formulation.

## 4. The remaining quantitative issue

For the specific family, a proper exceptional equation of degree less than $K$ on $L$ and a multiplicative constant at most $2^{.0009n}q!$ at exponent 1.01 would rule out the hypothesized first failure in this range. A bound solely in terms of dimension for arbitrary systems of forms would be suspect. In the chart $z=1$ the parameters have $O(\log n)$ height, while the list coefficients can have $\Theta(n)$ height. The arbitrary-constant clause permits deleting all points of bounded parameter height, and no degree bound in that clause prevents the deletion of the grid. The exact degree calculation quantifies this issue. No sharp height estimate for growing systems is inferred from the fixed-system lemma.

[Exact checks](check_periodic_family.py) test the embedding, forced proportionalities, full grid size and logarithmic determinant identities on small examples.
