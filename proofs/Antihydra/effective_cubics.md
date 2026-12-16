# Explicit block lengths for the two cubic tests

This is a research derivation. The first estimate uses the [effective abc bound stated in Theorem A](https://raw.githubusercontent.com/openai/math/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L123-L131). I have not audited the external proof. The second estimate is elementary. Both concern the exact shifted seed seven.

Use binary logarithms in this note. Put $d_0=7$, $d_{i+1}=\lceil3d_i/2\rceil$, $e=e(t,h)=\sum_{i=t}^{t+h-1}(d_i\bmod2)$ and $L=\log d_t>.58t$. Use the two lists of offsets $A_+=(4,6,9)$ and $A_-=(-3,-5,-8)$. Form the $3(h+1)$ integers
$$
 d_{t+i}+s,\qquad 0\le i\le h,\quad s\in A_\pm.
$$
Write $R_\pm$ for the product of distinct primes above $Z$ occurring in each list and $M_\pm$ for the lcm of the individual integers in each list. In the ranges below all entries are positive. Define $T_0(x)=x$, $T_{j+1}(x)=2^{T_j(x)}$.

For positive integers $t,h$ the following exact counts hold.

1. Assuming the reported effective abc bound, for $t\ge T_6(100(h+1)^3)$ and $3\le Z\le t/100$,
$$
 e=\operatorname{round}\left(\frac h2+\frac{\log(R_+/R_-)}{4L}\right).
$$
2. Unconditionally, for $t\ge 5(h+8)^3$,
$$
 e=\operatorname{round}\left(\frac h2+\frac{\log(M_+/M_-)}{4L}\right).
$$

The first cutoff is explicit but impractical. The moving forms statement in [the earlier derivation](radical_balance.md) does not by itself give such a cutoff, as [its authors note at line 350](https://raw.githubusercontent.com/openai/math/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L346-L351). The second test applies already to $h=50$ at $t=10^6$.

## 1. Common algebra

Let $D_i=2^i d_{t+i}-3^i d_t$, so $0\le D_i<3^i$. Scale the entries by $2^i3^{h-i}$ to obtain
$$
 X+b_{i,s},\qquad X=3^h d_t,\quad b_{i,s}=3^{h-i}(D_i+2^i s).
$$
By [the root count](radical_balance.md), after removing equal offsets the numbers of distinct entries are
$$
 r_+=3+h+2e,\qquad r_-=3+3h-2e.
$$
In brief the positive list repeats two earlier entries on digit 0 via $4\to6,6\to9$, and the negative list repeats two on digit 1 via $-3\to-5,-5\to-8$. The only longer matches join the two successive matches on the same path. Scaling does not change primes above 3.

## 2. One explicit abc triple for all distinct entries

Fix a sign and call the distinct integer offsets $b_1,\ldots,b_r$. Set $H=h+1$, $B=20\cdot3^h$. Their absolute values and pairwise distances are bounded by $B$, with $\log B<4H$. Use the rational partial fraction construction of [Scherr and Zieve, Separated Belyi Maps, p. 8](https://dept.math.lsa.umich.edu/~zieve/papers/mochizuki.pdf#page=8). Here the calculation is included to track constants. Set
$$
 a_j=\prod_{k\ne j}(b_k-b_j),\quad C=\operatorname{lcm}_j |a_j|,\quad m_j=C/a_j,
 \qquad \Delta=\prod_{j<k}|b_k-b_j|.
$$
Each $|a_j|$ divides $\Delta$. By partial fractions
$$
 \sum_j\frac{m_j}{x+b_j}=\frac C{\prod_j(x+b_j)}.
$$
In particular $\sum m_j=0$. Let $U(x)$ and $V(x)$ be the monic products of the translated factors raised to the positive and absolute negative powers, respectively. Their common degree $D$ satisfies
$$
 D\le r\Delta\le 2^{24H^3},\qquad \log\Delta\le18H^3.
$$
The displayed sum is the logarithmic derivative of $U/V$. At infinity its leading term is $Cx^{-r}$, so $U/V=1-Cx^{1-r}/(r-1)+O(x^{-r})$. Thus $\deg(U-V)=D-r+1$. On the real interval $x>B$ the ratio is strictly increasing to 1, so $U(X)\ne V(X)$.

Write $l=\log X$. At $X>2B$ the larger product is at least $(X/2)^D$. Put $g=\gcd(U(X),V(X))$. For a prime $p$, select a factor on each side with maximal valuation on its side. The smaller of those valuations is at most $v_p(\Delta)$ since the difference of the two factors divides $\Delta$. Both sides have total multiplicity $D$, hence $g\mid\Delta^D$. Finally
$$
 |U(X)-V(X)|\le 2(1+B)^D X^{D-r+1}
$$
by the sum of absolute coefficients. These estimates include large valuations at 2 and 3.

Apply effective abc with $\epsilon=1/(8D)$ to the two products and their difference after dividing by $g$. The largest term has binary log at least $D(l-1-\log\Delta)$. This exceeds $T_5(10^{15}(1+8D))$ because $l>.58t$, $10^{15}(1+8D)\le2^{40H^3}$, and $t\ge T_6(100H^3)$. Therefore the radical of the primitive triple has log at least
$$
 D(l-1-\log\Delta)/(1+\epsilon).
$$
Its primes are among those in the translated factors or the difference. Deducting the difference bound and the primes through $Z$ yields
$$
 \log R_\pm\ge (r-1-1/8)l-D(1+\log\Delta+\log(1+B))-1-5Z .
$$
Here $\sum_{p\le Z}\log p<5Z$ follows by summing the central binomial bound over dyadic intervals. The terms involving $D$ and the constant 1 cost less than $.01 L$ since they are bounded by $2^{32H^3}$. Also $5Z<.087 L$. The direct product bound $\log R_\pm\le r(l+1)$ costs at most $.01 L$ beyond $rL$. Consequently
$$
 (r_\pm-1.23)L\le\log R_\pm\le(r_\pm+.01)L.
$$
Subtracting gives error at most $1.24 L$ around $(4e-2h)L$, as required.

## 3. An elementary replacement

Choose the earliest representative of each distinct scaled entry, but use its **unscaled** value in the lcm. All other entries in that class are obtained from this representative by a factor $(3/2)^j$ with $j\le h$. Thus the full lcm is between the representative lcm and $3^h$ times that lcm. Each representative has binary log between $L-1$ and $L+h+1$ by $d_t\ge16$ and $d_{t+i}<(d_t+1)(3/2)^i$.

For two representatives with indices $i\le j$ and offsets $r,s$, their gcd divides
$$
 2^{j-i}(d_{t+j}+s)-3^{j-i}(d_{t+i}+r),
$$
a nonzero integer of absolute value at most $19\cdot3^{j-i}$. For a list of positive integers the log lcm is at least the sum of their logs minus the sum of pairwise log gcds, by considering each prime separately. With at most three entries per index, the log loss is at most
$$
 4.25\binom{3H}{2}+9\cdot1.585\frac{h(h+1)(h+2)}6 .
$$
The binomial term includes pairs at equal indices. Thus for either sign
$$
 r_\pm L - 3H - 4.25\binom{3H}{2}-2.378h(h+1)(h+2)
 \le \log M_\pm\le r_\pm L+3H^2+1.585h .
$$
The combined error on subtraction is below $2.9(h+8)^3$ by expansion, hence below $L$ in the asserted range. This proves the second formula with error less than $1/4$ before rounding.

## 4. A sufficient direction at a first failure

Take any decomposition into blocks in either valid range after an initial directly treated prefix. The formulas give exact block scores by $3e-h$. In particular at a first failure $N$ every suffix of length $h$ must have $e(N-h,h)\le\lfloor(h-1)/3\rfloor$. One can therefore exclude that failure by finding a single admissible suffix with
$$
 \frac{M_+}{M_-}>d_{N-h}^{4\lceil h/3\rceil-2h-2}.
$$
This follows from the strict rounding margin, and the same holds for $R_+/R_-$ in its range. No argument here guarantees such a suffix at every $N$. The formulas translate the remaining sign question and do not settle it.

## 5. Explicit longer-block bound with only large primes

Under the same effective abc assumption take integers $k\ge2$, $h\ge\max(k,8)$ satisfying
$$
 t\ge T_6(100(k+1)^3),\qquad h\le\sqrt{t/(100k)},\qquad 3\le Z\le th/(100k).
$$
Then
$$
 \left|\frac{e(t,h)}h-\frac12-\frac{\log(R_+/R_-)}{4hL}\right|<\frac{.75}{k}.
$$
The tower cutoff here depends only on precision. In particular at the upper end of the block range one can discard primes up to order $t^{3/2}/k^{3/2}$.

To prove this, keep just the earliest representative per class, and split the $h+1$ time indices into consecutive pieces of at most $k$ indices. Within each piece start the local recurrence afresh at its left endpoint. The relation of having identical scaled values is unchanged since the scale factor changes by a common multiplier. For $r'$ surviving representatives in that piece the proof of section 2 applies verbatim to their subset of offsets, using $k$ as the local length bound, and first using prime cutoff 3. It gives a lower bound $(r'-1.23)L$ for their log radical since the local start is at least $d_t$. For $r'\le1$ this is trivial.

Across pieces, subtract the pairwise log gcd bound of section 3 to pay for all overcounting. Removing primes through $Z$ now costs at most $5Z$ once. The upper bound for either radical is the elementary upper bound for the corresponding lcm. Combining the two signs as in section 3, the absolute error in the log ratio relative to $(4e-2h)L$ is at most
$$
 1.23\lceil(h+1)/k\rceil L + 2.9(h+8)^3+5Z.
$$
Divide by $hL$. The first term is at most $2.46/k$, the second at most $.4/k$ using $L>.58t$, and the third less than $.087/k$. Dividing by four gives the claimed frequency bound. Its error can overwhelm a one-step deficit. This estimate alone cannot decide a first failure.

## Verification scope

[The partial fraction check](check_effective_cubics.py) tests all 1,022 binary strings of lengths 1 through 9 on both sides, verifying the vanishing moments and the degree bounds. It also expands 372 illustrative pairs of polynomials of degree up to 500 and checks their difference and common divisors at three arguments. [The lcm check](check_lcm_balance.py) uses integer comparisons at the cutoffs for $h=1,2,4,6,8,10$, scans 201 starting indices for each of two seeds over 12 lengths, and tests the four-step example from 21. The short scans contain misses of the stronger quarter-unit margin outside the guaranteed range. These tests do not check the external abc theorem.
