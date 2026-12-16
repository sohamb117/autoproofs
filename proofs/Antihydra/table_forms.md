# Keeping the original radical on products of rank-one tables

Research argument for independent checking. The geometric input is [Theorem A in the reported Vojta manuscript, lines 239–277](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex). I have not independently audited it. The packing and valuation statements are elementary. All logarithms in the combinatorial estimates are binary.

## A limit to avoidance at five terms

Consider the lists in [four_sums.md](four_sums.md) at a putative sufficiently large first failure $n$, with $\ell=\log n$ and $q=\Theta(n/\ell)$. These have $q$ positive entries with sum $H$ and the additional entry $-H$. Every partition into four nonempty blocks avoids every fixed homogeneous equation on the sum hyperplane eventually. The corresponding five-block assertion is **false** for these lists, even in degree two.

Indeed all but $o(q)$ entries take the form
$$
 X_i=3^J (2/3)^i c_i
$$
where $i$ is the distinct starting position and the number of labels $c_i$ is at most $n^{.9993}$ eventually. In the [dictionary estimate](sparse_masks.md) include the allowed length and padding flags, so the stripped coefficient is multiplied by a fixed power of 3 determined by that length and padding. The log count $.9992\ell+O(\log\ell)$ suffices. The seed, large groups and groups receiving from large groups are the omitted $o(q)$.

Partition the starting positions into intervals of length $W=\lceil n^{.99965}\rceil$. Pair entries arbitrarily within each interval and label class, discarding at most one per class there. The number discarded is at most $\lceil n/W\rceil n^{.9993}=o(q)$. Arrange the pairs $(X_i,X_j)$, $i<j$, by their common gap $s=j-i$. Each gap gives a two-row table whose columns have the same ratio $(2/3)^s$. There are at most $W=o(q)$ tables. Singleton columns may be set aside. All but $o(q)$ entries can thus be covered by disjoint rectangles of four entries satisfying $x_{11}x_{22}=x_{12}x_{21}$, by pairing columns within each table. Make those four entries singleton blocks and put everything else in the fifth block. This proves the obstruction.

One special five-block case does retain complete avoidance. If $-H$ is alone, eliminate the seed block. Three variables have the prescribed units and start orders in [four_sums.md](four_sums.md), and the fourth has order $N=v_2(H)$. As in section 3 there, any monomials of equal weight must have the same exponent on $-H$, since all start orders are $N-K$ modulo $(d+1)K$ and the degree is at most $d$. Factor out that common power on the lowest face. The three-variable proof applies unchanged, including the strict bound below $K$ on extra valuation. This treats every fixed equation simultaneously in the sense of that note. The rectangle obstruction uses a merged negative block.

## A height inequality on the tables themselves

Fix a finite collection of table shapes $a_j\times b_j$, $1\le j\le m$, allowing $1\times1$. Take nonzero rational entries of rank one in each table. Append the negative sum $-H\ne0$ of all entries. Assume the parameter space has positive dimension. For each fixed $\epsilon>0$, under Theorem A, a proper closed subset of this parameter space can be removed so that
$$
 \boxed{H_*\le R_*^{1+\epsilon}}
$$
on all remaining rational points. Here $H_*$ is the maximum absolute entry and $R_*$ the product radical of the **original** full list after clearing denominators and dividing by its gcd. No row sums, column sums or table sums are included in $R_*$. The constant one uses the prescription of an arbitrary integer additive constant in Theorem A at the expense of enlarging its exceptional set.

The ambient higher abc statement alone could remove the entire table variety. The point here is that the new exception is proper **inside** that variety.

### Logarithmic sections

Write $x_{j,rs}=z_j u_{jr} v_{js}$, with the first $u$ and first $v$ of each table equal to 1. Normalize one $z$ to 1. This parametrizes the nonzero rank-one entries projectively by a split torus of dimension
$$
 D=\sum_j(a_j+b_j-1)-1.
$$
Let $U_j=\sum_r u_{jr}$, $V_j=\sum_s v_{js}$ and $S_j=z_j U_j V_j$, so $H=\sum_j S_j$. Work on the open torus subset $H\ne0$. Write $\Omega$ for the wedge of logarithmic differentials of all free coordinates. Changing the normalized $z$ changes this form by a sign since the coordinate change on the scale torus is unimodular.

On a smooth projective compactification resolving the boundary and projective entry map, with reduced normal crossings boundary $D_0$, the forms
$$
 \Omega,\qquad (x_{j,rs}/H)\Omega
$$
are sections of $K_X+D_0$. To see this they are regular on the indicated open subset. It suffices to express each as a wedge of logarithmic differentials of nonzero rational functions, up to sign. At the generic point of any boundary divisor write each such function as a power of a uniformizer times a unit. Only one copy of the logarithmic differential of the uniformizer can contribute, giving at worst a simple pole. There is no requirement to add divisors inside the open set where apparent poles have already cancelled.

Fix an entry in table $j$. In its row variables replace the usual logarithmic basis by $d\log(u_{ji}/U_j)$ for all $i\ne r$, including the normalized first variable when appropriate. This multiplies the top wedge up to sign by $u_{jr}/U_j$. For the first omitted coordinate this is the determinant of the identity minus a rank-one matrix, equal to $1/U_j$. For any other omission use $\sum_i (u_{ji}/U_j)d\log(u_{ji}/U_j)=0$ to replace a row. Do the same with the column variables, giving $v_{js}/V_j$.

For $m>1$ normalize a scale other than $z_j$ and replace $d\log z_j$ by $d\log H$. All the other differential directions are already present, so the remaining factor is $S_j/H$. For $m=1$ this factor is 1 and no scale differential is needed. The product gives exactly $x_{j,rs}/H$. This identity is in the function field even when some table sum vanishes at particular points.

### Applying the reported theorem

Take $A$ the pullback of $\mathcal O(1)$ for the projective list of all original entries and $-H$. It is big since the parametrization is generically invertible. The displayed sections give this same projective map up to a fixed sign. Thus $K_X+D_0-A$ has an effective representative: in local coordinates divide the sections by the corresponding projective coordinate sections of $A$, using a coordinate nonvanishing at the point. These local quotients agree by the rational map identity. In particular
$$
 h_{K_X+D_0}\ge h_A-O(1)
$$
off a proper closed subset. Here $h_A=\log H_*$ with the coordinate presentation. We use characteristic-zero resolution, keeping the open set unchanged.

Outside a fixed finite set of primes, if the original primitive projective entries including the total are all units at a prime, the scale and row and column ratios are units and the normalized total is a unit. Hence the point reduces inside the open set. This follows also by spreading out the isomorphism with the open torus chart. Consequently the truncated counting function is at most $\log R_*+O(1)$. In particular a vanishing row or column sum introduces no additional prime cost. Apply Theorem A over the rationals in degree one with rational $0<\eta<\epsilon/(1+\epsilon)$ and an additive constant sufficiently negative to absorb the two fixed errors. Enlarge the proper closed set by the fixed exceptional divisors above. The result is $(1-\eta)\log H_*\le\log R_*$ as asserted. This is an existence argument, with no numerical estimate of the exceptional set.

## Consequences for the orbit

**Five-block rectangles.** For a single $2\times2$ table, the parameter space has dimension two. A proper exception projects into a curve or finite set in the coordinates $[x_{11}:x_{12}:x_{21}]$ since these three recover the fourth entry projectively. This triple is available by merging $x_{22}$ and the negative total into one fourth block. For any fixed exponent, the four-sum avoidance property therefore excludes that exception for all sufficiently large horizons, simultaneously across the rectangles. The new height inequality applies to each rectangle and its negative sum. The same proof applies to arbitrary four positive block sums satisfying the rank-one equation, with their combined complement the negative fifth block. For five-block partitions with $-H$ alone, the ordinary fixed four-positive-entry higher abc theorem applies by the separate avoidance argument above.

**The full list.** Keep each two-row table intact and regard leftover entries as singleton tables. If $P$ pairs were packed in $m_2$ two-row tables and $s$ entries remain single, then $q=2P+s$ and
$$
 D=P+m_2+s-1=(1/2+o(1))q.
$$
Every putative sufficiently large first-failure list in this construction has $H_*>2^{.0009n}q!R_*^{1.01}$, so for $\epsilon=.01$ it must land in the new proper exception for **each** such packing. This uses no compression of the radical.

There is a serious remaining obstruction. The table ratios are powers of $2/3$ with exponents below $W$. A proper exceptional subset can contain all these choices, for example by a polynomial in one row ratio of degree $W$. Nothing above excludes this, bounds the residual degree in the table coordinates or synchronizes exceptions across different table shapes. The full-list inequality cannot yet be applied pointwise to conclude survival.

[Exact small checks](check_table_forms.py) verify the wedge determinants by rational linear algebra, including normalized coordinates, and exercise the pairing rule. These are not a verification of Theorem A or of the asymptotic threshold.
