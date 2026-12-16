# Proving the three-block radical bound on exceptional curves of ratios

This research argument assumes [Theorem A of the December Vojta manuscript](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L239-L251) for rational points. I have not audited its proof. The argument uses the [pair escape lemma](pair_escape.md), based on the classical p-adic Subspace Theorem. It gives an alternative to excluding each exceptional surface from the orbit. Some surfaces, including ones nonlinear in the endpoint, can be retained while proving the radical bound on them.

## Statement

Put $a=2/3$, $b=\log_2 3$, $d_0=7$, $2d_{l+1}=3d_l+w_l$, $w_l=d_l\bmod 2$, $U_l=a^l d_l$. Take $0<i<j<N$ with $w_i=w_j=1$. Set
$$
 X=U_i,\quad Y=U_j,\quad Z=U_N,\qquad t=Y/X,\quad u=Z/Y.
$$
Let $K$ be one plus the last one before $N$, so $Z=2^Nv/3^K$ in lowest terms. Define $R$ to be the radical of the product of the reduced numerators of
$$
 7,\quad X-7,\quad Y-X,\quad Z-Y,\quad Z
$$
together with 6. The middle three quantities are the successive digit sums in the same normalization. Thus $R$ is the radical of the three integer block coefficients, the terminal integer $v$ and 42, since adjusting powers of 2 and 3 does not matter.

Consider a fixed geometrically integral curve of pairs $(t,u)$ over the rationals, with both projections nonconstant. On its smooth projective normalization $C$ write $q=\deg t$, $h=\deg u$, and let $D$ be the reduced union of the inverse images of $0,1,\infty$ under both functions. Count geometric points. If
$$
 2g(C)-2+\#D\ \ge\ q+h, \tag{1}
$$
then on all samples lying on this curve, as $i\to\infty$,
$$
 \boxed{\log_2 R\ge \log_2(2^Nv)-o(N)=bK-o(N).} \tag{2}
$$
Equivalently for every $\epsilon>0$ one has $2^Nv\ll_{C,\epsilon} R^{1+\epsilon}$, using $\log_2(2^Nv)\ge N$. This is the three-block height bound even when the triple is confined to a fixed exceptional surface in $(X,Y,Z)$. It does not cover arbitrary exceptional surfaces.

## Height and prime accounting

Use the product of the $X$-line with $C$, with boundary the three fibers $X=0,7,\infty$ and the pullback of $D$. The rational samples eventually lift uniquely off the singularities and avoid each fixed proper closed set. Indeed any curve on the product has image of dimension at most one under $(X,t,u)\mapsto (X,Xt)$, contrary to pair escape for $X,Y$ along an infinite subsequence. The same argument disposes of isolated singular samples.

Write $H$ for absolute logarithmic height in bits. The log canonical height on the product is at least
$$
 H(X)+H(t)+H(u)-o(N).
$$
The first factor has log canonical degree one. On the second, the difference between the log canonical bundle and the two pullbacks of $\mathcal O(1)$ has nonnegative degree by (1). After adding an arbitrarily small positive rational multiple of an ample divisor its height is bounded below, since a positive degree divisor on a smooth projective curve is ample. The ample heights needed here and in Vojta are $O(N)$ by the rational inverse to the normalization map on an open set, or by comparison with the pullback under $t$. Hence Vojta gives an upper bound for the displayed sum of heights by the truncated count plus $o(N)$, taking arbitrarily small fixed tolerances.

Outside a fixed finite set of primes including 2, 3 and 7, the truncated count charges each prime once if one of $X/7,t,u$ reduces to $0,1,\infty$. If all $X,Y,Z$ are units, a contact requires one of the three block differences to vanish modulo the prime. If $Z$ is a nonunit the prime is already counted in $R$. Remaining contacts must divide $X$ or $Y$ with $Z$ a unit.

For a positive rational $x$, write $n(x),d(x)$ for reduced numerator and denominator. Put
$$
 G_1=\gcd(n(X),d(t)),\qquad G_2=\gcd(n(Y),d(u)).
$$
Every remaining prime divides $G_1G_2$. If it divides $Y$, use $Yu=Z$ with $Z$ a unit. Otherwise use $Xt=Y$ with $Y$ a unit. Thus the count is at most $\log_2 R+\log_2(G_1G_2)+O(1)$. At the same time exact fraction reduction gives
$$
 H(X)+H(t)+H(u)\ge H(Z)+\log_2(G_1G_2).
$$
This proves (2) since $Z>1$. It is essential to retain the intermediate product. At a prime dividing only $Y$, the height of $Z/X$ alone can miss the cancellation.

## A family with algebraic endpoints of arbitrary degree

Let $F,G$ be nonconstant rational maps over the rationals. Suppose $F(u)=G(t)$ defines a geometrically integral curve (take the fiber product on the two projective lines). Write $q=\deg F\ge2$, $h=\deg G$. Suppose
$$
 F(1)=G(1)=c,\qquad F(0),F(\infty)\ne c,\qquad
 e=e_F(1)<q,
$$
where $e$ is local degree. Let $r$ count distinct preimages of $c$ other than 1 under $F$, and $s=e_G(1)$. Assume $sr\ge q$ or that all these other preimages are simple. Then (2) holds on this curve for $i,j-i\to\infty$, **without imposing a cut-ratio restriction**.

Indeed $t-1$ and $u-1$ have respective sizes comparable to $a^i$ and $a^j$, since both cuts are ones and the normalized orbit is bounded above and below. In a local coordinate at $c$ the equality forces $ej=si+O(1)$ where $s=e_G(1)$. Thus $s>e$. If this fails there is no sequence under consideration.

By [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) for $u:C\to\mathbb P^1$,
$$
 2g-2+\#D=h+
 \sum_{u(P)\notin\{0,1,\infty\}}(e_u(P)-1)
 +\#\{P:t(P)\in\{0,1,\infty\},\ u(P)\notin\{0,1,\infty\}\}.
$$
Use just the points over $t=1$ with $u$ equal to another preimage of $c$ under $F$. For such a preimage of multiplicity $m$, the local equation after invertible analytic coordinate changes is $v^m=w^s$. The normalization has $\gcd(m,s)$ branches of local degree $s/\gcd(m,s)$ for $u$. Thus their total contribution is **$s$ per distinct other preimage**, regardless of $m$. The sufficient condition is
$$
 sr\ge q. \tag{3}
$$
This holds automatically when all other preimages are simple, by $s(q-e)\ge(e+1)(q-e)\ge q$, or when $s\ge q$. Multiplicities cannot simply be counted as distinct preimages.

In particular take $F(u)=u^q$ for any $q\ge2$. All other preimages of 1 are simple. For example $u^q=1+(t-1)^s$, $s\ge2$, gives a geometrically integral curve since the polynomial in $u$ is Eisenstein at any simple root of $1+(t-1)^s$ over the complex numbers. These equations involve endpoints of unbounded algebraic degree, with estimates for each fixed curve.

## Rational homogeneous formulas

For $u=g(t)$ a nonconstant rational function the same test applies on the projective line itself. A single critical point of $g$ mapping outside $0,1,\infty$ suffices since $q=1$. So does any of $g(0),g(1),g(\infty)$ outside that set. For a real polynomial with $g(0)=0$, $g(1)=1$, and positive leading local coefficient of even order in $g(t)-1$ at 1, the maximum on $[0,1]$ is greater than one and occurs in the interior. Thus the critical point test applies. This covers the example at the end of [the denominator note](mixed_poles.md) for every $m\ge2$, now by proving the desired radical bound directly.

## Checks and limits

[The arithmetic checker](check_curve_radical.py) tested all 1,763 eligible triples through time 24 for four seeds. In 1,751 cases a contact lay outside the target radical. The two exact cancellations covered them. It also tests the degree inequality for simple other preimages and checks branch totals for repeated roots. These computations do not verify Vojta or establish a cutoff. Uniformity over changing curves and a bound for unrestricted many-block tuples remain open.

## Arbitrarily many fixed blocks

Take scoring positions $s_1<\cdots<s_m<N$, $s_{m+1}=N$, and $X_l=U_{s_l}$. Write $r_l=X_{l+1}/X_l$ for $1\le l\le m$. Replace $R$ by the radical of 42, the numerators of $X_1-7$ and all $X_{l+1}-X_l$, and the numerator of $X_{m+1}$. Suppose the vector of ratios lies on a fixed geometrically integral curve $C$, now denoting its smooth projective normalization, and each $r_l$ is nonconstant on it. Put
$$
 D=\bigcup_l r_l^{-1}\{0,1,\infty\}\quad\text{(reduced)}.
$$
Then (2) holds as $s_1\to\infty$ if
$$
 2g(C)-2+\#D\ge\sum_l\deg r_l. \tag{4}
$$
Use the product of the $X_1$-line and $C$, which is generic along the samples by projection to the pair $X_1,X_2$. The lower height is $H(X_1)+\sum H(r_l)-o(N)$. Each prime missing from $R$ is paid by the last nonunit $X_l$ in the chain, since the next value is a unit. The sum of the log gcds of $n(X_l)$ and $d(r_l)$ is bounded by the height sum minus $H(X_{m+1})$, by telescoping. The proof uses no spacing restriction between these cuts. In applications with genus greater than one, finiteness of rational points on the fixed curve alone would already exclude an unbounded sample sequence. The rational-curve case of (4) is especially relevant for the height argument.

For instance, let $r_1=t$ and for $l\ge2$ let
$$
 r_l=1+(t-1)^{a_l}L_l(t),
$$
where $a_l\ge2$, $L_l$ is linear of positive slope, $L_l(0)=(-1)^{a_l+1}$ and $L_l(1)>0$. Assume $r_l$ has simple roots and, outside $0,1,\infty$, its roots and the root of $L_l$ are disjoint from the prior boundary. These conditions can be satisfied inductively. For any old point other than $0,1,\infty$, at most two slopes give a new contact. For multiple roots away from zero the slope must be a critical value of the nonconstant rational function $[-1/(t-1)^{a_l}-(-1)^{a_l+1}]/t$. Simplicity at zero rules out one more slope. There are infinitely many positive integral choices left. The initial boundary has three points. Each new polynomial adds $a_l$ nonzero roots and one new point over 1. Hence $\#D=2+\sum_l\deg r_l$, exactly the threshold. This is a family of exceptional equations on which the bound holds, without a claim that the orbit realizes it.

### Multiple independent curves and free ratios

Partition the $m$ ratios into $p$ consecutive nonempty groups. Each group may satisfy its own fixed curve condition (4). A free ratio is a singleton on a projective line of degree one. The product argument still works if the samples eventually avoid each proper closed set on the product of the $X_1$-line and the $p$ curves. The log canonical bundle is the sum of the pullbacks and the prime and height accounting is unchanged.

There is a sufficient test involving just the **group starts**. Let $l_1=1,l_2,\ldots,l_p$ be the indices of the first ratios in the groups. Assume $s_1\to\infty$ and, for every fixed positive integer $d$, all distinct nonnegative exponent vectors of total degree at most $d$ give dot products with $(s_{l_1},\ldots,s_{l_p})$ whose minimum pairwise separation tends to infinity. No separation is imposed on the remaining positions. Then [the interior cut lemma](internal_cuts.md) applied to $X_{l_1},\ldots,X_{l_p},X_{m+1}$ gives the required genericity. Indeed these $p+1$ values are rational functions on the product. Every proper subset has image of dimension at most $p$ on their domain, contradicting that lemma along an infinite subsequence. There are only finitely many singular ratio tuples on each curve, and infinitely many visits to any one would fix its group product, giving a relation on adjacent group vertices. This also justifies using the normalization.

Thus in this setting the separation test drops from all $m$ interior positions to $p$ positions. All constants may depend on the curves and the number of groups. This does not address increasing dimension at a single first failure.

The checker also verified telescoping and missing-prime coverage on 8,000 chains with three through seven ratios at horizon 24.
