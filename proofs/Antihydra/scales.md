# Quantitative bounds for repeated blocks and rank in Antihydra

Research proof for review. This develops [the fixed-copy argument](reuse.md) with [Evertse and Ferretti, Theorem 2.3, equations (2.19)–(2.25), and Proposition 17.5](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=10). Neither GRH nor abc is assumed. The quantitative distinction is that we count exceptional scales with the number of copies allowed to grow. The exceptional scales are not located.

Write $w_i=d_i\bmod2$, $d_0=7$, $2d_{i+1}=3d_i+w_i$, $a=2/3$, $b=\log_2 3$ and $\alpha=b-1$. Let $P_N(m)$ be the number of distinct contiguous length-$m$ words among the first $N$ digits. The following two conclusions are independent of the unknown parity density.

* For integer $K\ge1$,
$$
 \#\{j\ge0:P_{12K\cdot 2^j}(2^j)\le K2^j\}
 \le \exp\exp(C K\ln(2K)). \tag{1}
$$
Thus for a density-one set of integers $j$, the infinite word has at least $c\,2^j\ln\ln j/\ln\ln\ln j$ different length-$2^j$ factors. This many already occur in a prefix of length $O(2^j\ln\ln j/\ln\ln\ln j)$.
* Put $m=2^j$ and arrange the first $qm$ bits in $q$ consecutive rows of length $m$. For fixed $0<\eta<1/b$, the number of $j$ for which their rational rank modulo the constant row is at most $(1/b-\eta)q$ is at most $\exp(C_\eta q^2)$. In particular one may take $q$ growing as a sufficiently small multiple of $\sqrt{\ln j}$ on a density-one set of indices.

All constants in the counting arguments can be made effective. No onset for the absence of individual exceptions is claimed.

## 1. An interval-theorem calculation

Here is the common device. The boxes of translates in the qualitative proof are replaced by an ordered set $V$ of $L$ levels, with integer exponents $0=e_0<e_1<\dots<e_{L-1}\le DN$. At each level take the rational coordinates $X_{uj}=a^{e_u}t_j$, $0\le j\le k$, where
$$
 t_0=1,\quad l_0=0,\quad |t_j|\le1,\quad 3^{l_j}t_j\in\mathbb Z,\quad 0\le l_j\le N .
$$
Write $n=(k+1)L\le D$, $n\ge2$, $D\ge100$. At infinity and 3 use coordinate forms. At 2 and a subset $U$ of levels replace $X_{u0}$ by a fixed rational form $F_u$ consisting of $X_{u0}$ plus a combination of coordinates $X_{vj}$ with $v\ge u,j>0$ or $v>u,j=0$. Require
$$
 |F_u(X)|_2\le 2^{-e_u-N},\qquad |F_u(X)|_\infty\ge a^{e_u}.
$$
The matrices have determinant 1. At other places use coordinate forms with weight zero. Assume
$$
 s=bL\sum l_j/N-|U|\le -\sigma L \tag{2}
$$
for a fixed $0<\sigma<1$.

Use log bounds divided by $N$ on the three sets of local forms as follows. At infinity take $-\alpha e_u/N$, at 2 take $-e_u/N$ minus 1 at a replaced entry, at 3 take $b(e_u+l_j)/N$. Their sum is $s$. Round each upwards to the next multiple of $\tau=\sigma/(100D^2)$, then subtract the respective column mean at each place and divide by $A=16D$. This gives weights satisfying (2.7)–(2.9) of the paper, since the sum of the three column ranges is less than $16D$. With $Q=2^{AN}$, $R=2n$, $\delta=\sigma/(2An)$, the twisted height is at most
$$
 2^{N(s+3n\tau)/n}\le Q^{-\delta}.
$$
This follows by inserting the bounds in (2.13) of the paper. The outside norms are 1 since the coordinates are integral there and include 1. The determinant factor is 1.

### Excluding the distinguished subspace

Let $B\ge2$ bound the Euclidean heights of the forms, each of which is 1 for a coordinate form. Let $T$ be the exceptional space for these weights. By the paper $T$ is rational and its Euclidean Plücker height is at most $B^{4^n}$. Suppose that
$$
 \alpha(e_{u+1}-e_u)>\log_2(2n^2)+ (4^n+2)\log_2 B \tag{3}
$$
at every consecutive pair of levels. If $X\in T$, neither $X_{u0}$ nor the form $F_u$ where present, as functionals restricted to $T$, can be spanned by strictly later coordinates. Indeed choose a basis of such later coordinates, extend it to a coordinate basis on $T$ and use Cramer's rule. The ratios of coordinate minors are bounded by $H_2(T)$ using primitive integer Plücker coordinates. The coefficients of $F_u$ have size at most $B^2$ if $B$ also bounds the Euclidean norm of its primitive coefficient list, as it does here by the coefficient 1. Thus the sum is bounded by $n^2 B^2 B^{4^n}$ times $a^{e_{u+1}}$. At the final level no later coordinates are available. This contradicts the real lower bound.

For clarity take $r=\dim T$. Choose a coordinate basis on $T$ from the last level backwards, including $X_{u0}$ at every level before filling the other slots. At 2 do the same, giving first priority at that level to $F_u$ where present. This works because the spans of all forms from each suffix of levels equal the corresponding coordinate spans by triangularity. In particular the numbers of basis elements at each level agree at the three places. Use the same coordinate basis at infinity and 3. Before rounding, summing the selected bounds gives at most $s$: all level contributions cancel, all the $-|U|$ savings remain, and only nonnegative $bl_j/N$ charges could have been lost. After rounding and centering the sum is at most
$$
 s+3r\tau-(r/n)s<0
$$
since $r<n$. By the minimum in (2.19) the weight of $T$ is negative. This contradicts (2.21), which compares it to the zero space of weight zero. Thus the exceptional space contains no such point.

For any one system of forms and rounded bounds the interval theorem now covers all qualifying $Q$ by $[1,C_0)$ and at most $\exp(O_\sigma(D))$ intervals $[Q_i,Q_i^{\omega_0})$, with $\omega_0=\delta^{-1}\ln(3R)$. Here $C_0=\max(H_{\mathcal L}^{1/R},n^{1/\delta})$. If the candidate $N$ increase by factors of at least 2, each latter interval contains $O_\sigma(1+\ln D)$ of them. The initial interval contains $O_\sigma(1+\ln D+\ln\ln B)$, since $\ln H_{\mathcal L}=O(n^2\ln(nB))$ by clearing a common denominator for the at most $2n$ primitive form lists and bounding minors. Both applications below have (3) as written and $\ln\ln B\le D^{O(1)}$.

## 2. Equal rows

For fixed $q$ and $m\ge4$, the first row is nonconstant. Pick a basis of rows modulo constants beginning with it, of size $k$. All $q$ rows are linear combinations of these rows and the constant vector with rational coefficients given by an invertible binary minor as in [the earlier proof](reuse.md). There are at most $\exp(O(q^2))$ coefficient tables, since the chosen columns across all rows give a binary $q$ by $k+1$ table, plus basis indices. Coefficient numerators and denominators cost $O(q\ln(2q))$ bits by determinants.

Write $T(W)=\sum_{i<|W|}W_i a^i/3$, and $y=a^m$. For each basis row take $t_j=T(W_j)$ with $l_j=m$. Concatenating rows gives
$$
 F=7+T(W)=7+\sum_{i<q} y^i\left(c_{i0}(1-y)+\sum_{j=1}^k c_{ij}t_j\right)=a^{qm}d_{qm}.
$$
The first row is a basis row, so $c_{00}=0$. Take $L=\lceil 4q/(b\eta)\rceil$, $e_u=um$, $0\le u<L$. For $u<L-q$ use $F_u=y^uF/7$, expanded linearly. These satisfy the requirements of section 1 with $N=qm$ and $s=bLk/q-(L-q)\le-3b\eta L/4$. Take $\sigma=b\eta/2$, $D=O_\eta(q^2+100)$ a common dimension bound, and $\ln B=O(q^3+1)$. The normalized weights are independent of $m$, so the rounding needs just one choice per table. Scales failing the gap test number $O_\eta(q^2+1)$ because $m=2^j$. The interval count times the number of tables proves the rank assertion.

## 3. Reducing arbitrary matches to finitely many displacements

Take $m=2^j$, $N=12Km$. If $P_N(m)\le Km$, greedily copy any length-$m$ substring previously seen (overlap allowed) and otherwise emit one literal bit. The final tail costs less than $m$ literals. At most $12K$ copies cover at least $5N/6$. For an overlapping copy of displacement $p<m/8$, the source and copy together have period $p$. Discard the first $p'=\lceil m/(8p)\rceil p<m/4$ bits of its target and copy the rest with displacement $p'$. Otherwise retain the original displacement. Split each retained copy into at most eight parts no longer than its displacement. Thus at most $96K$ disjoint copies, each entirely from material preceding its own start, cover at least $5N/8$. The remaining literal gaps have total length $G\le3N/8$.

Subdivide the gaps so that every output bit is in a complete translated elementary literal piece. To see the bound on these cuts, mark all source endpoints, and trace an endpoint strictly inside an earlier target back by that target's displacement, marking every visited point. Stop at gap interiors or existing segment boundaries. The number of new gap cuts is at most twice the number of targets. Every subdivided target now maps to a concatenation of whole earlier subdivided pieces since its endpoints map to marked endpoints. Induct from the left. There are $k=O(K)$ positive-length elementary literal pieces. Every occurrence starts at its literal start plus a subset sum of the $O(K)$ displacements, because an ancestry visits each target at most once. Consequently all starts are subset sums of $r=O(K)$ integers in $[0,N]$. There are at most $2^r$ occurrences because the starts are distinct.

Set $t_j=T(W_j)$ for the elementary literals, with $l_j=|W_j|$. Then
$$
 F=7+\sum_{h\in\mathcal H}a^h t_{j(h)}=a^N d_N,
$$
where $\mathcal H$ is the set of occurrence starts. It remains to find many translated equations, with a fixed finite choice of coefficients and well-separated levels. The next step is needed because the displacements need not be multiples of a common large length.

## 4. Clustering translates

Take $M=\lceil 100(r+1)^2\rceil$. For $0\le t\le M$ let $A_t$ consist of all sums of the $r$ generators with integer coefficients in $[0,t]$. Thus $A_t+\mathcal H\subset A_{t+1}$. Write $D$ for an integer at least 100, $rM+1$, $2^r$, and $(k+1)(M+1)^r$, taking the smallest such integer. Then $D\le\exp(O(K\ln(2K)))$.

Among the ordered distinct elements of $A_M$, there are fewer than $D$ consecutive gaps. Put $B_0=2^{100D^2}$. Choose $W=B_0^i$ for some $0\le i<D$ such that there is no gap in $(W,B_0W]$. Partition at gaps larger than $B_0W$. Each cluster has width at most $DW$, and cluster minima are separated by more than $B_0 W$. Denote by $c_t$ the number of clusters meeting $A_t$. For some $t<M$ one has $c_{t+1}\le1.5c_t$, since $c_0=1$ and $(1.5)^M>(M+1)^r$.

Use just the clusters meeting $A_{t+1}$. Let $e_u$ be the least element of $A_{t+1}$ in the corresponding cluster, and let $U$ consist of clusters meeting $A_t$. For $u\in U$ let $f_u$ be the least element of $A_t$ in that cluster. Then $f_u\ge e_u$, and $f_u+h$ belongs to $A_{t+1}$ in some cluster $v\ge u$. Use
$$
 F_u=X_{u0}+\tfrac17\sum_{h\in\mathcal H} a^{(f_u+h-e_{v})-(f_u-e_u)}X_{v,j(h)}=a^{e_u}F/7
$$
where $v=v(u,h)$ as above. Both differences in parentheses lie between zero and $DW$. The integer shift in this coefficient has absolute value at most $DW$. Thus $F_u$ has coefficient 1 on $X_{u0}$ and uses no earlier levels. Its real value is at least $a^{e_u}$ and the required 2-adic estimate holds.

Now $L=c_{t+1}$ and $s\le(3b/8-2/3)L<-.07L$. Take $\sigma=.06$. With $B=2^{20D^2 W}$ all form heights are at most $B$, by clearing $7\cdot6^{DW}$ and summing at most $D$ monomials. This gives (3) as written, because $\alpha B_0 W>\log_2(2D^2)+(4^D+2)20D^2W$. Also $e_u\le rMN$, as required.

Finally, $\log_2 W\le 100 D^3$. Specifying each form requires at most $D$ terms with coordinate indices and integer shifts of at most $DW$ in absolute value. The weights prior to rounding lie in $[-4D,4D]$. There are thus at most $\exp(D^{O(1)})$ choices of forms and rounded weights, including the dimensions and the choices of $W$. For each fixed system $A$ is fixed, so successive $Q$ in the dyadic experiment have successive logarithms in ratio at least two. Section 1 gives (1) after summing over all systems. This counts bad scales and does not assert they form a bounded initial interval.

## 5. Varying the parameter

On $J/2\le j\le J$ take $K=\lfloor c\ln\ln J/\ln\ln\ln J\rfloor$ for sufficiently small fixed $c>0$. Then the right side of (1) is at most $\exp((\ln J)^{1/2})=o(J)$. On adjacent dyadic ranges of $J$ this proves the density-one statement. The analogous choice $q=\lfloor c_\eta\sqrt{\ln J}\rfloor$ gives $o(J)$ exceptional indices for rank. Both choices can be taken constant on each such range.

These bounds leave the linear density problem open. In particular the number of groups in the earlier [tilted compression argument](toggles.md) is much larger than the number controlled here.

[Finite tests](check_scales.py) check exact parsing and source tracing on 18,584 word/window combinations with 32,514 nonoverlapping target pieces. A separate check of the translated coefficients includes 21,340 terms, of which 224 use negative shifts. The cluster checks deliberately use small gaps for testing the algebra, not the astronomical height thresholds in (3).
