# Recovering signed differences from several projections

Research proof for independent review. This extends [the two-window entropy calculation](horizon.md), based on [Yi Yu's longer finite-window bound](https://aixiv.online/abs/2612.02187). The new observation is that exact prefix arithmetic lets us recover a *signed difference* of two parity words from the digits outside any of several blocks. Hölder's inequality then bounds collisions more strongly than the maximum size of a fiber. The finite calculation below is elementary. The growing-prefix assertion uses the [effective Subspace Theorem statement checked at MIT](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#EffectiveSubspaceProved), with the interpretation in [uniform.md](uniform.md). I have not audited that proof or checked priority.

## Results and scope

Write $H(x)=\lfloor3x/2\rfloor$. An even input scores 2 and an odd input scores $-1$. All logarithms are binary unless indicated. Take seeds
$$
 x=x_0+2^L z,\quad 1\le x_0\le 2^L,\quad 0\le z<2^d.
$$
They have identical first $L$ parities, and their next $d$ parities give each binary word once. A local deficit at length $v$ means fewer than $v/3$ evens in positions $L,\ldots,L+v-1$.

* For $L=0$, the fraction with any deficit at lengths from $d$ through $\lfloor 2.416d\rfloor$ is at most $2^{-10^{-19}d}$ for sufficiently large $d$. By taking the ceiling of $\log X$ this gives a power saving also for $x\le X$ and lengths starting at $\lfloor\log X\rfloor$ (use the binomial bound for the one earlier length). The classical Subspace Theorem suffices for this part.
* With the reported effective theorem the analogous fraction for a **local** deficit at lengths from $d$ through $\lfloor2.365d\rfloor$ is at most $2^{-10^{-19}d}$ uniformly in $x_0$ and $L$ for large $m=L+d$ with $d\ge m/(\log m)^{1/7}$. For bounded $m/d$ the qualitative theorem again suffices.
* At $L=2^{38}$ and $d=65536$ the fraction for lengths $65536$ through $146800$ is strictly below $2^{-96}$, for every $x_0$, by direct integer certificates. This last estimate needs no prime hypothesis.

These are bounds on proportions. Even in the last case $2^{65536-96}$ candidates are far too many to exclude the particular $x_0=8,z=0$. A first global failure after a surviving prescribed prefix implies a local deficit. A padded word that is not an integer trajectory need not satisfy the congruences used below.

## 1. Counting projected collisions

For bits $e_i=H^i(x)\bmod2$ put $D_s(e)=\sum_{j<s}2^j3^{s-1-j}e_j$. Then $2^sH^s(x)=3^sx-D_s(e)$. At time $L$ our input is $H^L(x_0)+3^L z$. The earliest differing bit detects exactly the valuation of a difference of $D_s$ values. This proves the parity bijections.

Let $Y$ be the residue of $H^{L+d}(x)$ modulo $2^r$, equivalently the next $r$ parity bits. For two colliding words of length $d$, the signed digit difference $c$ satisfies
$$
 3^m v\equiv D_d(c)\pmod {2^{r+d}},\qquad |v|<2^d ,
$$
where $v$ is the difference of the two $z$ values. We also use a more general situation with a word of length $f\le d$, congruence modulo $2^{r+f}$, and $|v|\le3\cdot2^f$.

Suppose we discard $h$ consecutive coordinates starting at position $i$, leaving $j=f-i-h$ after them. Two possible collision differences agreeing elsewhere would give
$$
 3^{m-j}V\equiv U\pmod {2^{r+f-i}},\qquad
 |V|<8\cdot2^{f-i},\quad |U|<2\cdot3^h . \tag{1}
$$
Indeed subtract witnesses, divide by $2^i$ (which divides their difference), then invert $3^j$. The remaining $U$ has digits between $-2$ and 2. If the two differences are distinct then $U\ne0$ and $3^h\nmid U$ by considering the last differing digit. If (1) has no such solution, the projection outside the discarded coordinates is injective on the set of collision differences.

Let $K$ be the number of ones in the support of $c$, meaning the number of nonzero digits. There are at most $2^{f-K}$ ordered pairs giving $c$. Thus the collision probability for uniform words is at most $2^{-f}\sum_c2^{-K(c)}$, summed over differences of colliding pairs. This also works with a fixed additional parameter in the mapping, uniformly if (1) excludes collisions for every value.

For $s=2,3,4$, partition the $f$ positions into $s$ nearly equal blocks. Assume each projection omitting one block is injective. Write $P_j$ for these projections. Since each position occurs $s-1$ times,
$$
 \sum_c 2^{-K(c)}=
 \sum_c\prod_{j=1}^s 2^{-K(P_jc)/(s-1)}
 \le (1+2^{-1/(s-1)})^{(s-1)f/s}.
$$
Here Hölder with exponents $s$ permits summing each projection over its full ternary cube, with symbols $-1,0,1$. The negative log collision probability is at least $C_s f/s$, where
$$
 C_s=s-(s-1)\log(1+2^{-1/(s-1)}).
$$
There is another version for two disjoint end projections of length $f-h$, $h\ge f/2$, each injective. Discard the nonnegative support weight between them and use Cauchy–Schwarz to get the negative log bound
$$
 f-(f-h)\log(3/2). \tag{2}
$$
In either case a source whose point probabilities are at most $2^{D-f}$ costs at most $2D$ bits in the bound, by comparing ordered-pair probabilities. Shannon entropy dominates negative log collision probability by Jensen's inequality.

## 2. Separation at the required scales

Set $b=\log3$, $a=b-1$, $\theta=1-1/b$. Use
$$
 r_s=\lfloor bd/s\rfloor+\lceil10^{-7}d\rceil\quad(s=4,3,2),\qquad
 r_*=\lfloor zd\rfloor,\quad z=1.416\ \text{or}\ 1.365 .
$$
For the first three use $f=d$ and the corresponding $s$ projections. For $r_*$ use (2) with $f=d$, $h=\lfloor(r_*-10^{-7}d)/b\rfloor$. In section 3 we also use $r_s$ for $s=4,3$ with $k=\lfloor r_s/b\rfloor$, $f=d-k$ and $s-1$ nearly equal blocks. In every case $r-bh\ge 5\cdot10^{-8}d$ for large $d$, $h>d/5$, $m\ge f$.

To exclude (1), consider $X=3^{m-j}V$ and $Y'=U$. If $U\ne0$ then $V\ne0$ by size. Also $X\ne Y'$ since $m-j\ge h$ and $3^h\nmid U$. Use coordinate forms at infinity and 3, and $X-Y',Y'$ at 2. The product of absolute values is at most
$$
 |V U|2^{-(r+f-i)}\le16\cdot2^{bh-r}.
$$
Primitive normalization only decreases this product. The projective height in bits is at most $4m$ and at least $r+f-i-bh-2\ge h-2$: the nonzero difference has magnitude at least $2^{r+f-i}$ and the common divisor is below $2\cdot3^h$. For bounded $m/d$ the classical [p-adic Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1) forces a finite set of projective points, contrary to this lower bound.

For the growing range, take $t=\lceil 2\cdot10^8 m/d\rceil$ in [the rational specialization](uniform.md) with dimension 2, using the second frame at 2. The negative product exponent is eventually greater than $4m/(t+1)$. All form heights are zero. The log of the threshold for the logarithmic projective height is $O((t+1)^6\log^7(2t+2))=o(\log m)$, so $h-2$ exceeds that threshold for sufficiently large $m$. The bounded relation in dimension 2 would bound the projective height by a fixed constant, again impossible.

## 3. Extra entropy from the earliest digits when $L=0$

Suppose the distribution is uniform on a subset of at least $2^{d-D}$ seeds, $D=10^{-18}d$. For $s=4,3$ use $r=r_s$, $k,f$ as above. Split the $d$ past digits into $k,f$ and write their two values as $D_k,D_f$. As in [the earlier entropy argument](horizon.md), use
$$
 P=2^{d+r},\quad M=2^{f+r},\quad
 A=-P^{-1}D_k\bmod 3^k,\quad
 J=\left\lfloor 3^k (3^{-d}D_f\bmod M)/M\right\rfloor .
$$
Given the future residue $Y$, $Z=A+J\bmod3^k$ has at most eight values. Indeed $x\equiv3^{-d}(D_d+2^dY)\pmod P$. On dividing by $P$ the first contribution modulo one is $A/3^k+D_k/(3^k P)$, the second differs from $J/3^k$ by less than $3^{-k}$, and $x/P\le2^{-r}\le3^{-k}$. The contribution of $Y$ is fixed. Collisions of $J$ meet the general hypothesis of section 1 since $M/3^k<3\cdot2^f$.

The suffix source has point masses at most $2^{D-f}$, so $\mathcal H(J)\ge C_{s-1} f/(s-1)-2D$. Also $\mathcal H(A\mid J)\ge k-D$, since the first word bijects to $A$ and the full source has entropy at least $d-D$. In particular $I(A;J)\le D$. The trit argument of [sections 2–3 of horizon.md](horizon.md) now gives
$$
 \mathcal H(Y)\ge k+\theta(\mathcal H(J)-D)-k(h_2(v)+v)-3,\qquad
 v=\sqrt{(\ln2)D/(2k)} .
$$
In detail, reveal trits from least significant first. Given both earlier histories the carry is fixed, and each new trit of $A$ has two possible values corresponding to the next reverse bit. Replacing this bit conditional also on the current $J$ trit by a fair bit costs mean total variation at most $v$ by the chain rule and Pinsker. The entropy error per trit on average is at most $h_2(v)+v$. A fair two-point trit added to a trit of entropy $H$ has entropy at least $1+\theta H$ by the earlier ternary inequality. The sum of conditional $J$ trit entropies loses at most $I(A;J)$. This proof requires no injectivity of the full suffix-to-$J$ map.

## 4. Converting four bounds to a survival window

Subdivide the future at $r_4,r_3,r_2,r_*$. Let $n_j$ be the four successive lengths, $B_j$ those words, and $e_j$ their expected counts of even inputs. Use $h_2$ for binary entropy. Here are the target probabilities in order.
    
| Case | $p_1$ | $p_2$ | $p_3$ | $p_4$ | $z$ |
|---|---:|---:|---:|---:|---:|
| $L=0$ | .3986 | .3467 | .21845 | .0708 | 1.416 |
| Local | .3435 | .309 | .26885 | .0708 | 1.365 |

For any set of at least $2^{d-D}$ seeds the entropy bounds above give, for each $j$,
$$
 \mathcal H(B_1\cdots B_j)\ge \sum_{i=1}^j n_i h_2(p_i).
$$
Here the ideal bounds divided by $d$ are $C_s/s$ at $s=4,3,2$ with the first two improved to $(1+\theta C_{s-1})/s$ for $L=0$, then $1-a(1-z/b)$ at the end. The [rational check](check_projection.py) gives slack greater than $.000020$ for each cumulative comparison at the ideal lengths. Shifting endpoints by $\le 2\cdot10^{-7}d$ costs less than $.000002d$ in these comparisons for large $d$, including the changes of $k,f,h$. The replacement loss is below $.000001d$ since $v<2\cdot10^{-9}$, with $2D$ and constants also absorbed. The first $d$ free bits already have at least $.499999d$ expected evens by their entropy.

To see the implication, let $a_i=h_2'(p_i)=\log((1-p_i)/p_i)$, positive and increasing. Subadditivity and entropy tangents imply each partial sum of $a_i(e_i-n_i p_i)$ is nonnegative. Summation by parts with the decreasing $1/a_i$ gives the same for the unweighted counts. For a length ending $t$ steps before the end in the last block, the entropy of the truncated concatenation is at least the full entropy minus $t$. Therefore the expected total including the past free digits is at least
$$
 .499999d+\sum n_i p_i -t\left(p_4+\frac{1-h_2(p_4)}{a_4}\right).
$$
The parenthesis is below $1/3$. The full sum exceeds $(d+r_*)/3$ with ideal slack above $.00013d$, which absorbs rounding. For lengths ending anywhere from $d$ to $d+r_2$, use the same truncation argument on a single future block of length $r_2$ with $p=.305$. Its entropy bound is strict. Both endpoints of the resulting affine lower bound exceed one third of the corresponding length, by the rational checks.

A subset with a deficit at a common length would contradict these expectations. Summing over $O(d)$ lengths gives the claimed bound. This also allows a direct prime-seed corollary if one assumes the [reported Dirichlet GRH](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). Among primes $p<2^d$ with shifted seed $p$, original input $p+1$, the proportion surviving through $\lfloor2.416d\rfloor$ tends to $1-((\sqrt5-1)/2)^3$. Indeed the first shifted bit is 1. The fair-walk comparison in [section 5 of horizon.md](horizon.md) through $\lfloor d/4\rfloor$ and the integer tail bound up to $d$ apply unchanged. The new late bound for all integers costs only a factor $O(d)$ when restricted to primes. The limit is a population statistic.

## 5. A numerical certificate without an asymptotic threshold

Fix $L=2^{38}$, $d=65536$, $r=52000$, $R=81264$. Use (2) at these two future lengths with $h=32768$ and $51200$ respectively. For the direct collision calculation we can replace the factor 8 in (1) by 2 because each witness is a difference of two $z$ values. For $i=0,d-h$ the script applies Euclidean reduction to the lattice
$$
 U=3^{L+d-j}V\bmod 2^{r'+d-i},\qquad j=d-i-h,\qquad r'\in\{r,R\}.
$$
It finds two basis vectors $(x,s),(y,t)$ with $x\ge 2\cdot3^h>y\ge0$, $st\le0$, and $|t|\ge2^{d-i+1}$. The determinant equals the modulus in magnitude. No nonzero integer combination has first magnitude below the threshold and second magnitude below $|t|$. Equal-sign coefficients with first coefficient nonzero violate the first bound, and opposite signs with second coefficient nonzero violate the second. The four extra bits-of-separation margins are 60, 61, 110 and 111.

If the deficit set at one length has size at least $2^{d-113}$, use $D=113$. The entropy of the past free bits is at least $d-D$, and the future entropies at $r,R$ are at least $d-a(d-h)-2D$ using the corresponding $h$. The verified target fractions are $.475$ for the past and $.305,.068$ for the two successive future blocks. The full expected number of evens exceeds $(d+R)/3$ by more than 46. Both truncated comparisons hold by the same tangent argument. Thus each length costs less than $2^{-113}$ in probability and the union costs less than $2^{-96}$.

Run [check_projection.py](check_projection.py) using Python 3. The optional gmpy2 package speeds up the Euclidean calculation. All logarithmic numerical bounds use rational upper and lower sums for the atanh series. This checks the constants and lattice claims, not the general entropy proof.
