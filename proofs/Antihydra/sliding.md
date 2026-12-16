# Entropy bounds for later windows of the Antihydra orbit

This research argument combines the [circular projections](circular.md) with the delayed blocks of [the progression estimate](stride_windows.md). It gives a bound at the fixed step $7\cdot3^L$, without averaging over $L$. The input for bounded $L/d$ is the [classical p-adic Subspace Theorem, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1). I have not checked priority or had the argument independently reviewed.

Let $T(x)=\lceil3x/2\rceil$, $E_n$ count odd inputs in positions $0,\ldots,n-1$, and $b=\log_2 3$. For every sufficiently large $d$, among $0\le z<2^d$ the fraction with $3E_n(x)<n$ at any $d-1\le n\le\lfloor A d\rfloor$ is at most $2^{-10^{-19}d}$ under either hypothesis:

* $A=2.644$, $x=u+c3^L z$, arbitrary integer $u$, fixed positive odd $c$, and $0\le L\le Kd$ for any fixed $K$.
* $A=2.755$, $x=1+z$.

The corresponding earlier windows were 2.460 for $c=1$ and 2.504 for consecutive seeds. The entire argument also works with floor instead of ceiling and even inputs counted instead of odd, by changing the sign of the digit sum and the target bit. Indeed $T^i(x)+1=H^i(x+1)$ for $H(x)=\lfloor3x/2\rfloor$. For the consecutive case bounded shifts in the origin are harmless in the trit argument below.

## Application to the actual starting value

If 7 survives through $L$, a first failure of $7(1+2^L z)$ at $L+n$ implies $3E_n(T^L(7)+7\cdot3^L z)<n$. Thus the first estimate controls this event simultaneously over the indicated range of $n$ for **every** $L\le Kd$. No exceptional strides need to be discarded. The individual $z=0$ has mass $2^{-d}$, smaller than the upper bound, so its status is undecided.

For the [ternary character correspondence](ternary_bands.md) one can now take $.475N\le j\le N/2$ in the [application of circular projections](circular.md). Indeed $.4/(.475b-.60)<2.644$. For $L=\lceil.60N\rceil$ and $d=\lceil\log_2(Z+1)\rceil=bj-L+O(1)$ the possible nonzero-weight labels are bounded by $2^{1+d-10^{-19}d}$ as there, using both sides of zero and the new window. This still allows the identity label.

## Separation with an intervening block

Use binary logs. Let $D_j(w)=\sum_{i<j}2^i3^{j-1-i}w_i$. Take the first $d$ parity bits $w$, skip $s$ bits $g$, and observe $r$ bits $Y$. We use only $0\le s\le .5d$, $0<r<2d$. For collisions of $Y$ let $C$ be the set of signed differences $w-w'$. Then
$$
 3^{L+d+s}c(z-z')+3^sD_d(w-w')+2^d D_s(g-g')\equiv0\pmod{2^{d+s+r}}.
$$
Indeed $2^j T^j(x)=3^jx+D_j$, and $r$ matching bits are equivalent to equality modulo $2^r$.

**Claim.** For fixed $\delta>0$ and all sufficiently large $d$, the projection of $C$ erasing any circular interval of $h<d$ digits is injective whenever
$$
 r+s-b(s+h)\ge\delta d. \tag{1}
$$
The gap costs only $(b-1)s$ bits in this condition.

Suppose two distinct differences have identical projections and subtract their witnessed congruences. Write $f=d+s$. Take the one or two ordinary intervals forming the erased interval and append the gap $[d,d+s)$ as one more interval when nonempty. For each interval $[i,i+\ell)$ with nonzero difference take the integer coordinate
$$
 X_i=2^i3^{f-i-\ell}D_\ell(e),
$$
where $e$ is the corresponding difference of signed differences. It has digits between $-2$ and 2. The last nonzero digit implies $0\le v_3(D_\ell(e))<\ell$, and $|D_\ell(e)|<2\cdot3^\ell$. Include $X_*=3^{L+f}cV$ when the difference $V$ of the two index differences is nonzero. There are at most four coordinates. They have distinct orders at 3, so every nonempty subsum is nonzero. Their sum $F$ is divisible by $2^{f+r}$.

Take pivot $p=*$ when present, otherwise any retained interval starting before $d$ (one exists). On any rational subspace containing the witness, we can choose restricted coordinates forming a basis including $p$ such that replacing $p$ by $F$ still gives a basis. In full dimension and dimension one this is immediate. In dimension two, if the pivot and $F$ are independent, some other coordinate must lie on neither line. Otherwise the coordinates on the pivot line sum to zero, impossible. If the two forms are dependent just extend the pivot. In dimension three with four coordinates let $a$ span the relation space. Omit a nonpivot index $j$ with $a_j\ne0$ and $a_j\ne a_p$. Such an index exists since otherwise the relation would be a nonzero multiple of a subsum. Eliminating $X_j$ gives coefficient $1-a_p/a_j$ on the pivot in $F$, as needed.

In this basis use the coordinate forms at infinity and 3, and replace the pivot by $F$ at 2. The log of the product of their absolute values is bounded above by
$$
 -(f+r)+d+b(s+h)+O_c(1)\le-\delta d+O_c(1).
$$
Indeed each interval contributes at most $1+b\ell$ after the powers of 2 and 3 cancel. An interval pivot adds at most its starting position $i<d$, and a star pivot costs at most $d+\log(2c)$. The large divisibility of $F$ accounts for the negative term.

The basis vector is integral. Its log projective height is at most $5(L+d)+O_c(1)$ and at least $\delta d-O(1)$ on each fixed subspace. For the latter assertion use the rational number $F/X_p$ with 2-adic order at least $f+r-d-b(s+h)-O_c(1)$, by the pivot estimates. Its log height is at most the basis height plus a fixed constant by linearity. The p-adic Subspace Theorem therefore puts the witnesses on finitely many proper subspaces when $L/d$ is bounded. Repeat with the basis choice just proved, ending at dimension one where the height bound is impossible. This proves (1).

**Conditional extension.** If the [effective rational specialization in uniform.md](uniform.md) of the [MIT project](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#EffectiveSubspaceProved) holds as stated there, the same argument works for $m=L+d$ with $d\ge m/(\log m)^{1/7}$. Use $t=\lceil100m/(\delta d)\rceil$ in dimensions at most four. Then $J(4,t)=o(\log m)$, the height exceeds $2^{J(4,t)}(A_0+5)$ for fixed form height bound $A_0$, and the additional product saving required after normalization is at most $[5m+O_c(1)]/(t+1)$. The relation heights are bounded independently of $t$ so there are finitely many choices at each descent. This extension relies on the previous translation, which I did not independently verify.

## Entropy on the delayed interval

Assume the distribution is uniform on a set of at least $2^{d-D}$ indices, $D=10^{-18}d$. The first words biject with all indices by oddness of the step. A difference $e$ occurs in at most $2^{d-|\mathrm{supp}(e)|}$ ordered pairs. Hölder over the $d$ circular projections, each retaining $d-h$ positions, gives
$$
 \sum_{e\in C}2^{-|\mathrm{supp}(e)|}
 \le (1+2^{-h/(d-h)})^{d-h}.
$$
Indeed distribute each digit weight equally among projections containing it, apply Hölder with exponent $d$, and sum over the full signed cube of each projection by injectivity. Thus by the collision probability and Jensen,
$$
 \mathcal H(Y)\ge d C_0(h/d)-2D,\qquad
 C_0(q)=1-(1-q)\log(1+2^{-q/(1-q)}).
$$

Let $M(t)$ be the **sum of the individual bit entropies** in the first $\lfloor td\rfloor$ positions after the initial $d$, divided by $d$. For $0\le y<t$ on our fixed grid put $s=\lfloor yd\rfloor$, $r=\lfloor td\rfloor-s$. Subadditivity applied only inside this later interval gives
$$
 M(t)\ge M(y)+C_0(t/b-y-10^{-9})-2D/d-o(1). \tag{2}
$$
We use this only for arguments in $(0,1)$, taking $h$ the floor of the argument times $d$ and $\delta=10^{-10}$. This adds lower bounds for disjoint sums of marginal entropies. No independence between the observed words is assumed.

For $x=1+z$ and grid points $t\le.65$, also use the [trit estimate in circular.md](circular.md) with $q=t/b-10^{-9}$:
$$
 M(t)\ge q+(1-1/b)(1-q)C_0(q/(1-q))-3\cdot10^{-7}-o(1). \tag{3}
$$
Specifically set $k=\lfloor\lfloor td\rfloor/b\rfloor$, $f=d-k$, erase $\lfloor qd\rfloor$ positions in the suffix collision proof there, and reverse the signs for the ceiling map. In that proof $k/d\ge q-o(1)$ and the expression $a+(1-1/b)(1-a)C_0(q/(1-a))$ increases in $a$ in this range, since $C_0$ increases and is bounded by one. The smallest $k/d$ exceeds .0314 eventually. This gives the claimed tolerance using the [trit entropy calculation](projection.md). The proof uses the small origin in bounding $x/2^{d+\lfloor td\rfloor}$, which is why we use only (2) for the arbitrary progression.

## Certified conversion to a survival window

[check_sliding.py](check_sliding.py) gives two finite lists of endpoints $t_i$, starting points $y_i$ and target probabilities $p_i$. Endpoint and start integers represent thousandths, probability integers represent hundred-thousandths. A start of $-1$ selects (3). Every other start is zero or a previous endpoint and uses (2). The script rounds the argument down with an upper bound on $b$ and uses a smaller coefficient $1-1/b$ in (3). For (3) the whole expression increases with $q$. Binary logarithms are bounded by rational series as in [the projection checker](check_projection.py). With $t_0=0$ and $H$ binary entropy, the check gives
$$
 M(t_i)\ge \sum_{j\le i}(t_j-t_{j-1})H(p_j)+10^{-6}-o(1).
$$
The first $d$ input bits have at least $.499999d$ expected ones by entropy and concavity. On future block $j$ the sum of individual entropies is at most $n_j H(p_j)+a_j(e_j-n_jp_j)$ for $n_j$ observed bits, $e_j$ expected ones and $a_j=\log((1-p_j)/p_j)>0$. Truncating the last block $i$ by $v$ bits loses at most $v$ bits of entropy. Thus all partial sums of $a_j(e_j-n_jp_j)$ are nonnegative except possibly the last, which is at least $-v(1-H(p_i))$. The $p_j$ decrease, so summation by parts with decreasing $1/a_j$ bounds total expected ones from below by
$$
 .499999d+d\sum_{j\le i}(t_j-t_{j-1})p_j
 -v\left(p_i+\frac{1-H(p_i)}{a_i}\right)-O(1).
$$
At both endpoints of every segment this exceeds one third of the observed length by at least $.0002d-O(1)$, as certified. Linearity covers its interior. Removing one input at length $d$ also preserves the margin needed for $d-1$. Hence no such large subset can fail at a common length. Summing over $O(d)$ lengths proves the stated bound.

The finite experiments also test (1) on small inputs. Of 552 parameter choices satisfying just the strict size inequality $3^{s+h}<2^{r+s}$, 197 pass all rotations and 355 fail at least one. This is a diagnostic of the necessity of the asymptotic qualification. It does not compute a threshold for the theorem.
