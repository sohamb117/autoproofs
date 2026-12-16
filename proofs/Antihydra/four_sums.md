# Simultaneous avoidance of all fixed four-term exceptional equations

This extends [partition_conics.md](partition_conics.md) to arbitrary equations of bounded complexity. The avoidance argument is elementary. The application uses the rational equation and upper estimate in the [reported minimal four-term theorem, lines 275–356](https://math.mit.edu/~drew/abc/logs/MinimalFourTermException.lean), which I have not independently audited.

## Result

Write $\ell=\log_2 n$, $d=\lfloor\ell^{1/5}\rfloor$, $h=\lceil\sqrt\ell\rceil$. Suppose the shifted orbit from 7 has $(n-1)/3$ odd inputs among the first $n$, including the case of first failure. For sufficiently large $n$, one can make the [one-copy construction](sparse_masks.md) with the following simultaneous properties.

* There are $q<.993n/\ell$ positive integer entries of total $H$, with group spans below $11\ell$. All lists after appending $-H$ and primitive normalization satisfy $H_*>2^{.0009n}q!R_*^{1.01}$. For every nonzero homogeneous polynomial of degree at most $\lfloor q^{2.066}\rfloor$ some permuted list avoids its zeros.
* **Every list** has the following property for **every** partition of its $q+1$ signed entries into four nonempty blocks. Eliminate the sum of the block containing the original first (seed) entry. In the remaining three sums, no nonzero homogeneous integer polynomial of degree at most $d$ with coefficients of absolute value at most $2^h$ vanishes.

In particular this avoids the pullbacks of **any fixed finite collection** of proper rational plane curves in the projective four-term sum hyperplane, in every ordering. Changing which sum is eliminated is an invertible linear change, so only fixed coefficients and degrees are introduced. The signed negative entry may share a block with positive entries.

## 1. Labels that break weighted progressions

For all indices $0\le i<n$ construct nonnegative integer labels $f(i)$ with maximum $T$ satisfying
$$
 \log(T+1)=O(\sqrt\ell\log(d+2))
$$
such that for distinct $i,j,k$ and positive integers $a,b$ with $a+b\le d$,
$$
 ai+bk=(a+b)j\quad\Longrightarrow\quad
 af(i)+bf(k)\ne(a+b)f(j).
$$

Use base $R=2^{\lceil\sqrt\ell\rceil}$, $p=\lceil\ell/\log R\rceil$ digits $i_s$ (least significant first), $G=16(d+1)^2$, $S=4(d+1)pR^2+1$, and
$$
 f(i)=\sum_s i_s^2+S\sum_{s=0}^{p-1}\left\lfloor4(d+1)i_s/R\right\rfloor G^s.
$$
The size bound follows immediately. If the labels obey the same relation, reduction modulo $S$ gives equality on the sums of squares since both sides are below $S$. The high parts then obey the relation componentwise by reduction modulo $G$ and induction, since each weighted digit difference has magnitude below $G$. Thus $|ai_s+bk_s-(a+b)j_s|<R$ by the floor errors. The index relation now holds digit by digit by reduction modulo $R$ and induction. Strict convexity of squared Euclidean norm contradicts equality on the sums of squares.

## 2. Prescribing low bits of the groups

Take $N=v_2(H)\ge n$ as in the one-copy identity. Define
$$
 L=h+2d+8,\qquad
 t=L+4+\lceil\log(6d(T+1))\rceil,\qquad
 K=L+dt+1,\qquad M=(d+1)K .
$$
Thus $M=O(\ell^{9/10}\log\ell)=o(\ell)$ and $t=o(\ell)$. Make every complete block start $i$ satisfy
$$
 i\equiv N-K\pmod M.
$$
For every group except the first, prescribe its integer value $X_i$ at its start $i$ by
$$
 X_i/2^i\equiv 5^{2^L f(i)}\pmod{2^t}.
$$
This is possible using just the first $t$ binary transfers of its block. At position $i+s$ sending its seed copy or keeping it changes the normalized value by $2^s3^{J-i-s}$, odd after the power of two is removed. Thus bit $s$ can be set uniquely without changing any earlier bit. All incoming transfers from the right are beyond these positions. The residual at the first digit is forced to 1 by oddness. No negative digit or second copy is needed.

For a signed partition eliminate the sum containing the seed entry. Each of the three other sums is either $-H$ alone or has valuation equal to the earliest start $i$ among its positive entries and normalized odd part congruent to the prescribed unit at $i$. Indeed other starts are at least $M$ later, and $N-i\ge t$ since even the final complete block has length at least $.583\ell$. The resulting three valuations are distinct. None of the four sums is zero by positivity and the unique negative entry.

## 3. The valuation proof

Let the three remaining sums be $X,Y,Z$ with orders $i,j,k$. Assign to monomial $X^uY^vZ^w$ the weight $iu+jv+kw$ before multiplying by its integer coefficient. For a homogeneous polynomial as in the result, distinct weights differ by at least $K$. If one variable is $-H$ alone, two monomials of equal weight must have the same exponent there, since modulo $M$ the weight difference is that exponent difference times $K$, and the degree is at most $d$. The other exponents then coincide by homogeneity and the two distinct remaining orders. In this case the unique least-weight term cannot cancel since its coefficient has order at most $h<K$.

Otherwise all valuations come from group starts. Again a single lowest term suffices. In the tied case reorder variables so $i<j<k$. The lowest-weight exponent triples lie on one line with primitive direction $(a,-a-b,b)$ for coprime $a,b>0$ satisfying $ai+bk=(a+b)j$. Since at least two triples occur, $a+b\le d$. In the 2-adic field the sum of lowest-weight terms factors as a monomial of that weight times
$$
 P(U),\qquad U=X^a Z^b/Y^{a+b},
$$
where $P$ is nonzero integral, of degree at most $d$, with coefficients bounded by $2^h$. Take the first occupied exponent on the line, using zero coefficients for gaps.

The unit $U$ equals $5^{2^L m}$ modulo $2^t$ with
$$
 m=af(i)+bf(k)-(a+b)f(j)\ne0,\qquad |m|\le2d(T+1).
$$
By successive squaring of 5 and the odd exponent case, $v_2(5^z-1)=2+v_2(z)$ for any nonzero integer $z$, including negative $z$ by inversion. Therefore $L\le v_2(U-1)=2+L+v_2(m)<t$. Write $P(1+V)=\sum c_s V^s$. Its coefficients have magnitude at most $2^{h+d+1}$ by summing binomial coefficients. The first nonzero coefficient has valuation below $L$, so its term strictly dominates the later ones at $V=U-1$. Hence $P(U)\ne0$ and $v_2(P(U))<L+dt<K$. All higher-weight monomials are divisible by at least the lowest power of two times $2^K$. Cancellation is impossible.

## 4. Checking the grouping costs

Use the notation and proof of [sparse_masks.md](sparse_masks.md). After the right-to-left cost threshold $W=.925\ell$ extend to the first start congruent to $N-K$ modulo $M$ encountered on the left. If none exists leave this incomplete block with the initial term. Completed blocks cost between $W$ and $W+(M+1)\log 3$ and the remainder costs at most the same upper bound. The $o(\ell)$ overhead leaves lengths of complete blocks between $.583\ell$ and $1.6\ell$, remainder length below $1.6\ell$, and the same bounds on block count eventually.

Place the regular mask window of length $B=\lfloor.57\ell\rfloor$ immediately after the prescribed $t$ positions. Likewise shift the large choice window of length $\lceil2.08\ell\rceil$ after them on groups of four or five blocks. Both fit with the last position untouched. Within a choice rule the forced bits are fixed, and the two entropy constraints in the regular window and the count of masks there are unchanged. The ordinary digits outside the window may be recorded at their original Bernoulli cost. Allow $t$ extra bits each for the forced outgoing and incoming transfers. Thus the log dictionary count per fixed length, terminal flag and marked count in the window is at most
$$
 W+.074\ell+(M+1)\log 3+2t<.9992\ell
$$
eventually. Even a group of five blocks receiving a large transfer has span at most $8\ell+t+\lceil2.08\ell\rceil<11\ell$. The $3$-adic order condition used for weighted interpolation is unchanged since the last occupied digit is fixed by the suffix, with coefficient 1, 2 or 4. The counts and cost bounds in the closing budget of the earlier proof therefore still apply. The new result is asymptotic. It does not inherit the earlier numerical cutoff.

## 5. Application and limits

For any fixed rational $c>1$ the reported four-term theorem gives a nonzero rational equation for the union of the exceptional curves. Homogenize and clear its denominators in each ordering. Each partition is in the required open set since every proper nonempty subsum of the signed list is nonzero. For all sufficiently large $n$ the second assertion applies to these fixed polynomials. Consequently the theorem's rational height bound applies **simultaneously to every four-block compression** with a constant depending on $c$ and the fixed auxiliary choices only. Even just a single fixed exceptional polynomial from four-term higher abc suffices for this consequence.

The radical of a block sum may have primes absent from its individual summands. Thus this does not yet bound the radical of the uncompressed list in the needed direction. For the growing-dimensional problem, all four-block pullbacks can be excluded simultaneously while retaining the original degree allowance for a remaining polynomial. Neither a classification of that remainder nor the needed height constant follows here.

[Small tests](check_four_sums.py) check the progression labels, binary prescription, and the valuations of ratios on tied monomial lines. The tests use small independent choices of digit base, degree and coefficient budget. They do not verify the external theorem or a numerical horizon for the asymptotic construction.
