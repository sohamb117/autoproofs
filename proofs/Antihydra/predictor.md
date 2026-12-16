# Uniform errors against periodic predictions for the actual orbit

Write $H(x)=\lfloor 3x/2\rfloor$, $x_i=H^i(8)$, $b_i=x_i\bmod 2$, $a=2/3$, $b=\log_2 3$, $\alpha=b-1$. Thus $d_i=x_i-1$ follows the shifted recurrence from 7 and $E_N=\#\{i<N:b_i=0\}$. Logs denoted by $\ln$ are natural, other logs are binary.

## Two results

1. Assuming the [effective Subspace Theorem checked at MIT](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#EffectiveSubspaceProved), for every sufficiently large $t$, take $T=\lceil .96t\rceil$. Predict the bits on $[t,t+T)$ by **any** periodic word with period $1\le p\le T/10$. The errors cannot all be covered by
$$
 k=\left\lfloor\frac{\ln\ln T}{7\ln\ln\ln T}\right\rfloor
$$
intervals of total length at most $.06T$. Integer intervals are half open. For a constant prediction alone the total length can be increased to $.24T$ with the same $k$. In particular every such late block has zeros and ones distributed across more than $k$ short intervals in this precise sense. This gives an effective but enormous threshold. I have not audited the external Lean proof.
2. Independently of that report, the [classical interval theorem of Evertse and Ferretti, Theorem 1.2 and (1.7)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4) gives
$$
 \liminf_{N\to\infty}\frac{E_N}{\ln N\ln\ln N}\ \ge\
 \frac1{3.3656\ln(1.96)}>.4414 .
$$
The same bound holds for the number of ones, and even for total errors when a new periodic prediction is chosen **separately** on each block of the partition $t_0=1$, $T_j=\lceil .96t_j\rceil$, $t_{j+1}=t_j+T_j$. In the latter assertion allow periods up to $10^{-7}T_j/\ln\ln T_j$ on sufficiently late blocks. This refines [the previous count](merged.md) using a weighted count of covers. A single prediction of period at most $N^\delta$ for $0\le\delta<1$ gives the same lower bound times $1-\delta$, by using only blocks with $t_j>N^{\delta+\epsilon}$ and then letting $\epsilon$ decrease to zero.

These are pointwise results for 8, applicable also to complements and thus to the shifted word. They are far short of the required $E_N\ge N/3$ for all $N$.

## 1. Arithmetic of errors

For a binary periodic pattern $v_i$ of period $p$ let
$$
 z_i=\frac13\sum_{j\ge0}v_{i+j}a^j,\quad Q=3^p-2^p .
$$
Then $0\le z_i\le1$, $Qz_i$ is integral, and $2z_{i+1}=3z_i-v_i$. On a block starting at $t$ we have
$$
 X_0+\sum_{j<U}Q c_j a^j=3a^U Q(x_{t+U}-z_U),
 \qquad X_0=3Q(x_t-z_0),\quad c_j=v_j-b_{t+j}. \tag{1}
$$
There is a second version with $Q=1$, $X_0=3(x_{t+p}-x_t)$, $c_j=b_{t+j}-b_{t+p+j}$ and $x_{t+p+U}-x_{t+U}$ on the right in place of $x_{t+U}-z_U$. Both follow by telescoping.

Group the nonzero digits inside each of $r$ disjoint covering intervals $[l_i,h_i)$ into one coordinate $X_i=\sum_{l_i\le j<h_i}Q c_j a^j$. Drop empty groups. No nonempty subsum vanishes. Without $X_0$ the earliest contributing index is unique at the lowest order at 2, and $X_0>3Q$ dominates the other terms in real magnitude. Write $F=\sum X_i$. Then
$$
 |F|_2\le2^{-U},\quad |X_i|_\infty\le3Q a^{l_i},\quad
 |X_i|_2\le2^{-l_i},\quad |X_i|_3\le 3^{h_i}\quad(i>0).
$$
The last bound uses that all denominators are powers of 3. At 3, $|X_0|_3\le1$.

## 2. Every late block by effective linear descent

For the first claim compare the two actual trajectories with shift $p$, using $U=T-p$. Any disagreement is an error of the original prediction either there or $p$ steps later. The error cover and its translate give at most $2k$ disjoint intervals after clipping and merging, of total length $B\le .12T$. For the stronger constant assertion use (1) with $p=1$, $Q=1$, $U=T$, $B\le.24T$.

In both cases $Q=1$ and $2^{.60T}<X_0$ for large $t$ since $7(3/2)^t<x_t\le8(3/2)^t$ and $x_{t+1}-x_t=\lfloor x_t/2\rfloor$. In the shift case $\log X_0\le .669T$ eventually, since $\alpha(1/.96+.1)<.669$. In the constant case $\log X_0\le .610T$. Thus, with $D=\max(100,2k+1)$,
$$
 \log X_0-U+bB+D\log3<-.008T \tag{2}
$$
eventually. In the constant case $ .610-1+.24(1.585)=-.0096$. The case $r=0$ contradicts divisibility at 2 immediately.

Use the [rational specialization and height bookkeeping](uniform.md) of the [published statement](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/logs/EffectiveSubspace.lean) with parameter 500, dimension at most $D$ and at most twice the dimension in forms. As in that calculation write $X=Mz$, with $z$ a subset of coordinates including $X_0$, initially $M=I$. At every stage the common denominator and all numerators of $M$ are bounded by $2^H$. The affine log heights of restricted coordinates and $F$ are at most $A=H+\lceil\log D\rceil+1$. The recurrence for a single elimination is
$$
 H_{\rm new}\le H+4^D(D+1)^2(2+A)+1
$$
by clearing the pivot in the primitive relation. In at most $D$ steps this gives $A\le2^{10D^2}(10D+1)=o(T)$, starting at $H=0$.

The parameters retain a nonzero group coordinate as well as $X_0$. Indeed a rational relation with maximum coefficient bounded by $2^{o(T)}$ cannot have a nonzero integer coefficient of $X_0$ since the other coordinates have magnitude at most 3. Here and in the elimination step use primitive integer coefficients. Hence all relations used in elimination involve only group coordinates. In particular $F$ retains coefficient 1 at $X_0$.

At infinity and 3 use the parameter coordinates. At 2 replace $X_0$ by $F$. The unnormalized product has log at most (2), since omitted interval lengths are nonnegative. The projective log height of $z$ lies in $[.60T-2,3T]$ by the ratio of $X_0$ to a group coordinate and clearing by $3^T$. All sup norms outside these three places are at most one. Thus the normalized product is at most $2^{-(\dim z+1/501)h(z)}$.

The threshold $2^{J(D,500)}(A+5)$ from the linked specialization is $o(T)$. Indeed $\ln J(D,500)=(3D+70)\ln(16(3D+1))+O(1)\le(6/7+o(1))\ln\ln T$. Hence the reported theorem supplies another primitive relation of log size at most $4^D(D+1)^2(2+A)=o(T)$. Eliminate a group coordinate. This process cannot reach dimension one, a contradiction.

## 3. Number of blocks sharing one cover

Fix an integer $K$ tending to infinity. Mark the bins containing at least one prediction error in a partition of $[0,T)$ into $m=\lceil7.102K\rceil$ equal half-open bins. Consider only blocks with
$$
 T\ge 10^8(K+1)^2,\qquad \log Q\le 10^{-6}T/K.
$$
An empty mark set is impossible by (1) with $U=T$ since $0<X_0<2^T$. Let a cover be any mask of at most $1.75K$ bins containing the marks, with a mark in each run of occupied bins.

For a fixed cover with $r$ runs the number of possible block indices is $O((K+1)^{16}4^r)$, even though the template may change. Here are the details to check the change from [the earlier argument](merged.md). Use (1) with $U=T$, grouping by runs. For a run with normalized endpoints $l,h$ the three log bounds in units of $T$ are
$$
 (-\alpha l+\eta,-l,bh),\quad \eta=10^{-6}/K+2/T.
$$
The initial row using $F$ at 2 is bounded by $(.585/.96+10^{-6}/K+5/T,-1,0)$. Hence the sum $S$ of the bounds is below $-.00005$, since $.585/.96+1.585(1.75/7.102)<.99994$. As in the earlier proof, subtract each column mean and divide by 4 to obtain the theorem's fixed weights, with height parameter $2^{4T}$ and exponent $1/(100000(r+1))$. To keep these weights independent of $T$, replace $2/T,5/T$ throughout by $2,5$ divided by $10^8(K+1)^2$ respectively. The column maxima sum to less than one after normalization since $S\ge-1$. The distinguished exceptional subspace is excluded by the subsum check. Theorem 1.2 gives the indicated bound since $T_j$ grows geometrically. Thus no union bound over pattern choices is needed.

## 4. Weighted covers

Put $z=.6$, $\lambda=1.2463$, $w_1=.003,w_2=.080,w_3=.088,w_i=.081$ for $i\ge4$. Give a nonempty mask of size $s$ weight
$$
 P=z^s\prod w_g,
$$
where the product is over **positive internal gaps** of length $g$. The sum over all masks of length $m$ of $4^r P$ is $O(\lambda^m)$. Indeed after weighting lengths by $\lambda^{-m}$, each further occupied bin is either adjacent or follows a positive gap and starts a new run. The total factor is
$$
 (z/\lambda)(1+4\sum_{g\ge1}w_g\lambda^{-g})<1.
$$
Initial and final gaps cost bounded geometric factors.

Every nonempty mark set of $k'\le K$ bins receives total weight at least $(.275z)^K\exp(-o(K))$ from its covers. To see this, leave exterior gaps alone. Between successive marked bins with $g$ unmarked bins, either fill the gap, or add $j<g$ bins from the two sides in $j+1$ ways. These choices are all distinct, and every occupied run touches a mark. Their polynomial for added length is
$$
 G_g(u)=u^g+\sum_{j=0}^{g-1}(j+1)w_{g-j}u^j,\qquad G_0=1.
$$
For every $0<u\le z$,
$$
 G_g(u)\ge .275(u/z)^{3/4}. \tag{3}
$$
[The exact rational checks](check_predictor.py) retain just the first eight summands when $g>8$, also dropping the full term for $g\ge11$, when the retained weights are constant. At a rational point the tangent $A+Bu$ to this lower polynomial has positive coefficients. The minimum of $(A+Bu)u^{-3/4}$ is at $3A/B$, giving the verified bound. The case $g=0$ is immediate.

For clarity about the upper limit on cover size, choose additions independently with probabilities proportional to the terms of $G_g(u)$. Write $J$ for their total length. The individual second moments are bounded uniformly for $u\le z$ by the geometric tail and the constant term at least $.003$. If $\mathbb E_z J\le .75K-K^{3/4}$, use $u=z$. Otherwise decrease $u$ until $\mathbb E_u J=.75K-K^{3/4}$ by continuity. In this case $u$ is bounded away from zero independently of $K$, since each mean is $O(u)$. Chebyshev gives probability $1-o(1)$ of $J\le.75K$ and, when $u<z$, $J\ge.75K-2K^{3/4}$. Their contribution to the cover weight is
$$
 z^{k'}\prod G_g(u)\ \mathbb E_u[(z/u)^J\mathbf1_{J\le .75K}].
$$
Using (3) on $k'-1$ gaps and $k'\le K$ gives the claimed lower bound.

Double counting with section 3 shows that the number of blocks admitting such a prediction with at most $K$ errors is at most
$$
 \exp\big((7.102\ln\lambda-\ln(.275z)+o(1))K\big)
 \le \exp(3.3656K)
$$
for large $K$. With $J_*=\ln N/\ln(1.96)+O(1)$ complete blocks choose $K=\lfloor(1-\epsilon)\ln J_*/3.3656\rfloor$. Ignore the first $\lceil\sqrt{J_*}\rceil$ blocks, after which both size conditions hold for all allowed predictions since $\log Q\le bp$. All but $o(J_*)$ remaining blocks have more than $K$ errors. Sum and let $\epsilon$ decrease to zero. Constant predictions give the two digit bounds.
