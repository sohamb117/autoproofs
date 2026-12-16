# Escaping exceptional polynomials using existing block boundaries

This improves [the earlier grouping argument](dictionary.md). The first failure, if at $n\ge10^6$, would give one $q\le1.5n/\log_2 n$ such that **for every** nonzero homogeneous polynomial in the $q$ positive coordinates of degree at most $\lfloor q/180\rfloor$ there is a grouped and permuted list outside its zero set with
$$
 H_*>2^{.001n}\,(q!/4^q)\,R_*^{1.01}. \tag{1}
$$
Here $H_*,R_*$ are the height and radical after primitive reduction. This is a statement about hypothetical first failures. No assertion of an available higher abc theorem with those constants is made. In particular the [reported SharpHigherABC formulation](https://math.mit.edu/~drew/abc/index.html) gives a polynomial and a constant with no such quantitative guarantees.

## A lemma for pairs of summands

Suppose there are $q$ positive entries summing to $H$. In each of $M$ disjoint pairs independently permit the change
$$
 (A+B,C)\longleftrightarrow(A,B+C)
$$
where $A,B,C>0$ and $A\ne C$. Assume all entries of every resulting list are distinct and the intervals $[\min(A,C),\max(A,C)+B]$ of the pairs are mutually disjoint. Allow all permutations. Then no nonzero homogeneous polynomial of degree at most $M+1$ vanishes everywhere (for $M+1\le q$).

**Symmetry.** Choose a homogeneous relation of least degree, if one exists in this range. Subtract its image under a transposition and divide by the difference of the two variables. The quotient is again a relation since entries never coincide, hence is the zero polynomial by minimality. The original relation is symmetric. Work over the reals, which suffices even for complex coefficients by taking parts. Write it using power sums $p_j$ of weight $j$ by Newton's identities. After $p_1=H$ this gives a nonzero polynomial in $p_2,\ldots,p_D$ of weighted degree at most $D$, the original degree. Indeed the power sums through $q$ are algebraically independent and homogeneity determines the exponent of $p_1$ uniquely for every monomial in the remaining variables. A nonzero constant cannot vanish.

**Rank.** The increment vector of a pair has entries
$$
 v_j=A^j+(B+C)^j-(A+B)^j-C^j
 =j(j-1)\int_A^C\int_0^B(x+y)^{j-2}\,dy\,dx .
$$
For any $m$ pairs the matrix of these entries in columns $j=2,\dots,m+1$ is invertible. Reverse integration orientations as needed, order by intervals and use multilinearity. Its determinant up to nonzero constants is an integral of a Vandermonde product of strictly ordered real numbers. Equivalently, a nonzero polynomial of degree below $m$ cannot have zero average on each of $m$ disjoint intervals with these positive measures.

**Mixed differences.** Let $r$ be the greatest ordinary degree in the remaining power sums, so $1\le r\le D/2$. In that degree the largest possible index is $J=D-2(r-1)$. Polarize that degree-$r$ part to a symmetric multilinear form on $J-1$ coordinates. The mixed difference in any $r$ different pair choices equals $r!$ times this form evaluated on the corresponding increment vectors truncated at $J$. Indeed lower terms cancel and each factor in degree $r$ must contribute a different change. All these evaluations are zero. With $r-1$ distinct indices fixed, at least $M-r+1\ge J-1$ vectors remain. By rank, the last argument can therefore be arbitrary. Repeating, freeing one slot at a time while avoiding only the remaining fixed indices, gives the zero multilinear form. This contradicts the choice of $r$.

## Fitting pairs into the critical tilt

All logs below are binary. Put $b=\log 3$, $a=b-1$, $h=a+1/3$, $l=\log n$. At first failure there are $k=(n-1)/3$ even inputs at positions $i_1<\cdots<i_k=J$. The positive terms are $7\cdot3^{J+1}$ and the atoms $2^{i_j}3^{J-i_j}$. As before their sum is $2^n v$ with $v<8(3/2)^n$. Keep the seed term separate. Group consecutive atoms according to their start coordinates
$$
 t_j=a i_j+j-1.
$$
These are the information costs before the marked digits under the Bernoulli law with probability $1/3$ of a mark. They are spaced at least $b$ apart. The full cost is less than $.9183n$.

Choose $L$ as below, $W=L-1.635\ge13$, and $\delta=.05$. Partition the cost line into half-open cells $[z+jW,z+(j+1)W)$ and ignore empty cells. Pair cells immediately left and right of boundaries $z+2jW$. A pivot is a mark in the first $\delta$ of the right cell whose previous mark and second following mark both lie at distance less than $W-\delta$ from it. Thus there is at least one mark on its left in the left cell and at least two beyond it in the right cell. It may be assigned to either cell independently. Every resulting group has span cost below $W+\delta+b<L$, including the last digit. There are at most $q\le .9183 n/W+3$ positive entries, including the seed.

**Counting pivots.** The gaps in excess of $b$ have sum at most $a(n-k)<.391n$. A missing predecessor or two successors excludes at most three indices. Excessive distance on the left costs at least $W-\delta-b$ of excess, and on the right at least $W-\delta-2b$, where each gap can count twice. Hence at least
$$
 k-3-\frac{.391n}{12.95-1.585}-\frac{.782n}{12.95-3.17}>.218n
$$
indices satisfy both distance conditions. Averaging the phase $z$ over $[0,2W)$ gives some phase with $M\ge .218n\delta/(2W)$. As $W\le l+1$ and $n\ge10^6$, this exceeds $q/180$.

**Separation.** Distinct groups have different 2-adic valuations, equal to their first positions. The seed exceeds the total atom sum. Take $A$ to be the left group before adding the pivot $B$ and $C$ the remaining right group. Thus $A\ne C$. Each later group is smaller than both $A$ and $C$. For $A$, at least the pivot and two further positions intervene before a later pair, and the infinite geometric tail starting three positions after an atom has size $3(2/3)^3<1$ times that atom. For $C$, there are at least two marks. If the later pair begins only two positions after its first atom, $C$ includes the immediately following atom, giving $1+2/3>3(2/3)^2$. At distance at least three the previous geometric bound works. This proves disjointness of the intervals, so the lemma applies.

## Numerical bound

As in [the dictionary proof](dictionary.md), all coefficients of spans below cost $L$ contribute at most
$$
 S(L)=\sum_{i\ge2,\ 2\le j\le i,\ ai+j<L}bi\binom{i-2}{j-2}
$$
bits of log radical, regardless of repetition. The gcd divides 7 by the seed and the last group. Thus $\log H_*-1.01\log R_*\ge .994n-7-1.01S(L)$. There is no separate charge for moving groups.

[The integer certificate](check_toggles.py) uses the same proof as in the dictionary calculation with $W=L-1.635$, $q/n\le .9183/W+3/n$, and checks $L\ge14.635$. It proves (1) and the claimed bound on $q$ over 3,580 intervals from $10^6$ through $2^{100}$ with minimum certified log margin above $.00161n$. For $l\ge100$, use $L=l-2\log l$. The same word count gives $S(L)\le1.355 n/l$ and $q/n\le .919/W\le1.2/l$. It suffices that
$$
 (.993-1.4/l)(l-2\log l-1.635)>.919(l-\log l-3.14),
$$
by $\log(q!/4^q)\le q(\log q-3.44)+\log q+2$. This holds at 100 and the derivative of the difference exceeds .05 thereafter.

[Exact small tests](check_moments.py) use rational cost coordinates with $.585$ in place of $a$, check interval disjointness directly, and test 63 nonzero moment determinants on real orbit data. These tests illustrate the algebra. The proof uses the exact logarithm.

## Asymptotic consequence

For large $n$ take $\delta=b$ and $W=L-2b$ with the same $L=l-2\log l$. The strict span bound follows from half-open cells. The gap test excludes $O(n/W)$ indices. Consequently some phase gives
$$
 M\ge (b/6-o(1))n/l,\qquad q\le (h+o(1))n/l.
$$
Thus any degree fraction below $b/(6h)\approx .2877$ is affordable **simultaneously** with any log constant below $\lambda q\log q$ for fixed $\lambda<(1-.01a)/h\approx1.0826$. This is a uniform size calculation for hypothetical late failures. The improved asymptotic rates have no asserted cutoff of one million. The earlier reservoir argument traded these two freedoms against one another.

## Counterexample even with the larger degree allowance

The paired lemma also shows the danger in a universal factorial bound. For $m+1=3M$ take $A=m^{10}$ and the $m+1$ terms $U_i=\binom mi A^i$ summing to $(1+A)^m$. Partition them into consecutive triples. In every triple merge either the first two or the last two, leaving $q=2M$ positive entries. Adjacent terms have ratio at least $m^9$. Thus the intervals are disjoint and all entries distinct for $m\ge2$. Permutations escape every polynomial of degree at most $M+1$.

The normalization loss is small. The first entry is either 1 or $1+mA$, coprime to $A$. The last is $A^m$ or $A^{m-1}(m+A)$. For the latter case the gcd need not be one, but is at most $1+mA$ by the first entry. Thus any height loss is $O(\log m)$. A merged pair at $i,i+1$ has value
$$
 U_i\frac{(i+1)+(m-i)A}{i+1}.
$$
Beyond primes up to $m$ and divisors of $A(1+A)$, only $M$ extra factors at most $2mA$ are charged. Hence
$$
 \log R_*\le (1+11/3+o(1))m\log m,\qquad
 \log H_*\ge (10-o(1))m\log m.
$$
The gap defeats even $\log C_q\le 1.1 q\log q$ with exponent 1.01. Thus the paired lemma alone does not justify a universal factorial bound. This example uses freely chosen binomial coefficients, outside the proposed seed-8 family.

[The exponent displacement obstruction](diagonal.md) keeps the seed and binary coefficients but changes the recurrence.
