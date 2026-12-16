# Circular projections of parity differences

Research draft for independent checking. This strengthens [the earlier projection bound](projection.md), building on [Yi Yu's finite-window problem](https://aixiv.online/abs/2612.02187). The key is to use **two disjoint intervals** in a single application of the Subspace Theorem. This lets us use every rotation of an interval, including those crossing the ends. The dimension stays at most three. I have not checked priority.

Let $H(x)=\lfloor3x/2\rfloor$, and let $E_v(x)$ count even inputs among the first $v$ terms from $x$, starting at index zero. Thus $E_v(8)$ counts odd inputs in the shifted orbit from 7. All logs are binary. Write $b=\log 3$.

For all sufficiently large $d$, the probability of any $3E_v(x)<v$ with $d-1\le v\le\lfloor T d\rfloor$ is at most $2^{-10^{-19}d}$ in these cases.

* $T=2.504$ for uniform $x\in[1,2^d]$.
* $T=2.460$ for uniform $x=u+3^Lz$, $0\le z<2^d$, arbitrary positive integer $u$, $L\ge0$, with $m=L+d$ and $m/d$ bounded by any fixed constant.

The [classical p-adic Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1) suffices. With the [reported effective result](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#EffectiveSubspaceProved) interpreted as in [uniform.md](uniform.md), the second statement extends to $d\ge m/(\log m)^{1/7}$. I have not independently audited the effective theorem. Taking $d=\lceil\log X\rceil$ gives at most $X^{1-10^{-20}}$ exceptional seeds up to $X$ for lengths from $\lfloor\log X\rfloor$ through $\lfloor2.504\log X\rfloor$.

## Separation

For a word $c$ put $D_f(c)=\sum_{i<f}2^i3^{f-1-i}c_i$. Consider all signed words $c\in\{-1,0,1\}^f$ admitting
$$
 3^m v\equiv D_f(c)\pmod{2^{r+f}},\qquad |v|\le3\cdot2^f,\quad f\le d.
$$
If $r-bh\ge\delta d$, $\delta=10^{-10}$, then erasing any $h<f$ consecutive positions modulo $f$ leaves an injective projection on this set for sufficiently large $d$.

Indeed suppose two different words agree outside the erased set. Split that set at the seam into at most two ordinary intervals. For each interval $[i,i+\ell)$ with a nonzero difference put
$$
 X_i=-2^i3^{f-i-\ell}U_i,\quad U_i=D_\ell((c-c')_{[i,i+\ell)}).
$$
Here $0<|U_i|<2\cdot3^\ell$ and $v_3(U_i)<\ell$ by the last differing digit, which is nonzero modulo 3. Include $X_*=3^m(v-v')$ if nonzero. The 3-adic orders are all distinct, so no nonempty subsum vanishes. Their sum $F$ is divisible by $2^{r+f}$.

Choose pivot $p=*$ if present and any coordinate otherwise. On any rational subspace containing this vector, of dimension $s$, select a basis of restricted coordinates including $p$ such that swapping $p$ for $F$ still gives a basis. This is immediate in full dimension or dimension one. In dimension two with three coordinates, if $p$ and $F$ are proportional, extend $p$ arbitrarily. Otherwise if every remaining coordinate lies on one of these two lines, the coordinates on the pivot line sum to zero, impossible.

Use those basis coordinates $z$ at infinity and 3 and the swapped basis at 2. The unnormalized product of absolute values has log at most
$$
 -(r+f)+f+\log6+\sum_i(1+b\ell_i)\le 5+bh-r.
$$
Indeed the star costs at most $f+\log6$ at infinity and 3 combined. Each interval costs at most $1+b\ell_i$ after its powers of 2 and 3 cancel, except that an interval pivot costs an extra $i\le f$ when there is no star. Dropped coordinates need no estimate.

The log projective height $H_z$ is at most $4m$ for large $d$. With restricted forms of affine log height at most $A$, it is at least $\delta d-O(A+1)$. To see this, the nonzero rational $F/X_p$ has 2-adic order at least $r+f-v_2(X_p)$, where $v_2(X_*)\le f+\log6$ and $v_2(X_i)\le i+1+b\ell_i$. Its log height is at most $H_z+O(A+1)$ by clearing the bounded number of denominators. Normalizing the product subtracts at least $sH_z$ in logs since $z$ is integral.

For bounded $m/d$, at each dimension $s\ge2$ the classical theorem therefore gives finitely many proper subspaces for each fixed choice of forms. Repeat on each, with the basis selection above. All choices at each stage are finite, so $A$ stays bounded. Dimension one contradicts the lower height bound. This deals with the exceptional subspaces.

For the growing range use $t=\lceil100m/(\delta d)\rceil$ in [the rational specialization](uniform.md). Then $H_z/(t+1)<\delta d-5$ eventually, and $J(3,t)=O((t+1)^6\log^7(t+2))=o(\log m)$. Hence $H_z>2^{J(3,t)}(A+5)$ for bounded $A$. The relation has coefficient bit lengths at most $4^s(s+1)^2(2+A)+1$, uniform in $t$. Restricting to its kernel again gives finitely many choices with bounded heights, as required for the same descent.

## Collision entropy

Write $K(c)$ for the support size and $P_j$ for each of the $f$ circular projections. Each position survives $f-h$ times. For any subset $C$ of the signed words above, Hölder gives
$$
 \sum_{c\in C}2^{-K(c)}
 =\sum_{c\in C}\prod_j2^{-K(P_jc)/(f-h)}
 \le (1+2^{-h/(f-h)})^{f-h}.
$$
Each factor after taking the Hölder power $f$ was summed over the full signed cube of length $f-h$ by injectivity. For any map of binary words whose colliding differences belong to $C$, each difference occurs at most $2^{f-K(c)}$ times among ordered pairs. With input masses at most $2^{D-f}$, Shannon entropy of the output is thus at least the negative log collision probability bound
$$
 f C_0(h/f)-2D,\qquad C_0(q)=1-(1-q)\log(1+2^{-q/(1-q)}).
$$

## Applying the bounds

Suppose at least $2^{d-D}$ seeds fail at a fixed length, $D=10^{-18}d$. Use the uniform distribution on them. The identity $2^dH^d(x)=3^dx-D_d(e)$ for input parity bits $e$ gives a bijection from the full progression onto all $d$-bit words by the first differing bit. Write $Y=H^d(x)\bmod 2^r$, equivalently the following $r$ parity bits. Collisions of $Y$ satisfy the required congruence with $f=d$ by subtraction.

Use $q=i/20$, $1\le i\le18$, $h=\lfloor qd\rfloor$, $r=\lfloor bqd\rfloor+\lceil10^{-9}d\rceil$. Thus $\mathcal H(Y)/d\ge C_0(q)-2D/d-o(1)$.

For the first theorem take $L=0$, skip $i=9,10$ and improve $i\le8$ as follows. Set $k=\lfloor r/b\rfloor$, $f=d-k>h$, $M=2^{f+r}$, $P=2^{d+r}$. Use $D_k,D_f$ on the initial and remaining bits respectively. Put
$$
 A=-P^{-1}D_k\bmod3^k,\qquad
 J=\lfloor3^k(3^{-d}D_f\bmod M)/M\rfloor.
$$
Collisions of $J$ satisfy the separation hypothesis since the two residues differ by less than $M/3^k<3\cdot2^f$. The suffix has masses at most $2^{D-f}$. By [the trit calculation in section 3](projection.md), with $\theta=1-1/b$, $w=\sqrt{(\ln2)D/(2k)}$,
$$
 \mathcal H(Y)\ge k+\theta(fC_0(h/f)-3D)-k(h_2(w)+w)-3.
$$
Here $h_2$ denotes binary entropy. That calculation uses $x/P\le3^{-k}$ to leave at most eight possibilities for $A+J\bmod3^k$ given $Y$, and $\mathcal H(A\mid J)\ge k-D$ for the error in replacing reverse bits by fair ones. Since $k/d\ge q-o(1)$ and $C_0$ is increasing and bounded by one, the normalized bound is at least
$$
 q+\theta(1-q)C_0(q/(1-q))-2.1\cdot10^{-7}-o(1).
$$

## Counting

[check_circular.py](check_circular.py) specifies the decreasing probabilities $p_j$ for the retained grid points in order. With successive future block lengths $n_j$ it certifies at every endpoint that cumulative entropy exceeds $\sum_{j\le i}n_j h_2(p_j)$. The ideal slack per $d$ exceeds $3\cdot10^{-7}$ before the trit loss, the common grid shift costs at most $10^{-9}+o(1)$ and replacing $b$ by its lower enclosure costs below $10^{-11}$. The first $d$ bits have expected even count at least $.499999d$ by entropy and concavity, which also covers $d-1$ for large $d$.

For a horizon ending $t$ bits before endpoint $i$ inside block $i$, remove the missing bits, losing at most $t$ bits of entropy. Write $n'_j$ for observed lengths and $e_j$ for expected even counts therein. By subadditivity and the entropy tangents, partial sums of $a_j(e_j-n'_jp_j)$, $a_j=h_2'(p_j)$, are nonnegative until the final sum, which is at least $-t(1-h_2(p_i))$. Since $1/a_j$ decreases, summation by parts bounds the expected total from below by
$$
 .499999d+\sum_{j\le i} n_jp_j-t\left(p_i+\frac{1-h_2(p_i)}{a_i}\right).
$$
The script checks both ends of each linear segment against one third of the observed length, with slack exceeding $.00005d$ before rounding and the common shift. Beyond the final grid point it checks the unchanged count against $Td/3$. This contradicts failure on the whole subset. A union bound over $O(d)$ lengths proves the claims.

## Application to seed 8

In [the exact character correspondence](ternary_bands.md) replace $j$ everywhere in the subgroup definitions by any integer $.482N\le j\le N/2$. The correspondence and label injectivity still hold since $P\mid Q$ and $ZX/P=2X/2^L$. Assume no earlier failure by $L=\lceil.60N\rceil$, with $N=3k+1$. Every retained $z$ then has at most $k-E_L(8)\le(N-L-1)/3$ even inputs in the remaining $N-L$ steps from $x_L+3^{L-j}z$.

Set $d=\lceil\log(Z+1)\rceil=bj-L+O(1)$, $Z=2(3/2)^L/3^{L-j}$. Split $|z|\le Z$ at zero, extending each side to $2^d$ consecutive indices away from zero. All seeds stay positive since $x_L>7(3/2)^L$. Now $(L-j+d)/d$ is bounded, and
$$
 d<N-L<2.460d
$$
eventually, since $.4/(.482b-.60)<2.460$. Thus the number of nonzero-weight labels, **including the identity if present**, is at most $2^{1+d-10^{-19}d}$. This saves a power compared with counting all candidates. The identity corresponds to $z=0$. The estimate leaves its membership undecided.
