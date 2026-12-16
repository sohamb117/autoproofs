# Simultaneous radical bounds on a short interval of the actual orbit

This is a conditional research argument. Its input is the rational-point case of [Theorem A of the December truncated Vojta manuscript](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L239-L271). I have not audited that proof. The argument below supplies its own exceptional-set reduction using a curve over the field of the offsets. It does not require an effective threshold, GRH, or a conjecture on the algebraicity of the real orbit limit.

## Result

Use binary logs, $\beta=3/2$, $b=\log 3$, $\alpha=b-1$. Write $d_0=7$, $w_i=d_i\bmod 2$, $2d_{i+1}=3d_i+w_i$. For $s\ge1$ take the newly introduced endpoint at step $s$ and the associated integer
$$
 Q_s=d_s+1-w_{s-1},\qquad D_s=2^s Q_s-7\cdot3^s
 =\sum_{i<s}2^i3^{s-1-i}w_i+2^s(1-w_{s-1}).
$$
Write $Y_s=\beta^{-s}Q_s$, $r_s=v_2(Q_s)$ and $\rho$ for the product of the different prime divisors greater than three. For a positive integer $A$ let $A^{(6)}$ be the result of stripping all factors of 2 and 3.

The strongest version, proved in the final section, counts the complementary digit sum too. For one sample it gives
$$
 \log\rho\big(Q_T D_T(3^T-D_T)\big)\ge 2T\log_2 3-o(T).
$$
For more samples the total loss of $\alpha T$ bits is charged only once.

Take any fixed number $k$ of distinct indices $S$ with $T=\max S\to\infty$ and $H=T-\min S=o(T)$. Set $P_S=\prod_{s\in S}Q_sD_s$. Then uniformly along all such choices,
$$
 \boxed{\quad r_T+\log\frac{P_S^{(6)}}{\rho(P_S)}
 \le \alpha T+o_k(T).\quad} \tag{1}
$$
A stronger statement is
$$
 \log\rho(P_S)\ge [kb+(k-1)\alpha]T-o_k(T). \tag{2}
$$
Here the error convention means for every sequence with relative span tending to zero, with $k$ fixed. In particular consecutive samples and arithmetically spaced samples are allowed. In [the earlier all-prime tree bound](all_tree.md) three or more run starts required a separation condition that could fail even on consecutive starts.

Indeed the intervals $\beta^{-s}[d_s,d_s+1]$ are nested and the new point is strictly interior to the previous interval. Thus all $Y_s$ are distinct in $(7,8)$, and $Y_s-7\ge1/3$ since the initial input is odd. Both $Q_s,D_s$ are prime to 3 by the recursion, and $D_s$ is odd. The value $r_s$ counts the run starting at $s$ if a switch occurred there, and is zero otherwise. The penultimate sample can start a run continuing past $T$. Use the **furthest run end** to include this case.

For arbitrary samples replace $r_T$ in (1) by
$$
 R=\max_{s\in S}(r_s+s-T).
$$
This is at least $r_T$, and $0\le\sum_{s\in S}r_s-R\le H$ since the nonempty runs are disjoint. Thus (2) is equivalent to the stronger version with $R$ and implies (1). For run starts only, $R=r_T$.

## Why a short list of offsets suffices

Put $x=d_T$, $y=\beta^T$, $c_s=\beta^{T-s}Q_s-x$, so
$$
 U_s=x+c_s=yY_s,\qquad V_s=x+c_s-7y=y(Y_s-7).
$$
The $c_s$ are pairwise distinct, have denominators dividing $2^H$ and absolute values at most $\beta^H$ by nesting. Their heights are $o(T)$. At any prime $p>3$, the valuations of $U_s,V_s$ are exactly those of $Q_s,D_s$ respectively. Write
$$
 L_Q=\operatorname{lcm}_{s\in S} Q_s^{(6)},\qquad L_D=\operatorname{lcm}_{s\in S}D_s^{(6)}.
$$
For $i<j$, $0<|2^{j-i}Q_j-3^{j-i}Q_i|\le3^{j-i}$ by nesting. Both $\gcd(Q_i,Q_j)^{(6)}$ and $\gcd(D_i,D_j)^{(6)}$ divide this integer, the latter after cancelling $2^i$. Consequently
$$
 0\le\log P_S^{(6)}-\log(L_QL_D)\le 2b\sum_{i<j\in S}(j-i)=O_k(H).
$$
This comparison keeps the two lcms **separate**. A large prime shared between a $Q_i$ and a $D_j$ must still be charged twice in the numerator.

## The geometric step, including algebraic exceptions

Suppose the stronger (1) fails with a fixed linear margin along a sequence. Pass to a subsequence generic on an irreducible variety in the variables $(c_s,x,y)$, ordering the offsets by time. Here generic means eventually outside every fixed proper closed subset defined over the rationals. This is obtained by minimizing dimension among varieties containing infinitely many samples, then choosing a component and a subsequence. All rational functions on the projected offset variety $B$ have height $o(T)$ where defined. Let $K=\mathbb Q(B)$ and write $u_1,\ldots,u_d$ for a transcendence basis selected from its coordinates. The function $y$ is transcendental over $K$, since otherwise the elementary root height bound for a fixed equation over $K$ would give $h(y)=o(T)$, whereas $h(y)=bT$.

We claim that **$x$ is transcendental over $K(y)$**. Otherwise the full function field is a finite extension of $K(y)$. Resolve a projective model over the rationals with maps to the projective lines for $u_i,y,x$ and the base, using a reduced normal crossings boundary consisting of the zero and pole supports of $u_i,y$ and the poles of $x$. The form
$$
 \Omega=d\log u_1\wedge\cdots\wedge d\log u_d\wedge d\log y
$$
is a nonzero log canonical section. Its zero divisor $E$ in the log canonical bundle has height $o(T)$ along the sequence. Indeed $x$ is integral, $y$ is a unit outside 2 and 3 and the count from the $u_i$ is $o(T)$. A point reducing into a pole of $x$ would map to infinity, impossible at a good finite prime. The ample height is $O(T)$ by the rational inverse to the chosen model on an open. Apply Theorem A for each fixed positive tolerance and use genericity. Effectivity is unnecessary.

On the smooth generic fibre curve the degree of $E$ cannot be positive. Otherwise some multiple of $E$ minus a fixed ample divisor has positive degree large enough to have a nonzero section there by Riemann–Roch. Extend it as a rational section on the total space. All remaining poles are vertical, and can be covered by pulling back a sufficiently large effective divisor on a projective base model containing their images. Its point heights are $o(T)$ by rational height comparison on the base. Thus the ample height would be $o(T)$, contradicting $h(y)=bT$.

After extending the base field algebraically and taking a geometric component, the log canonical degree on the curve is therefore zero. Indeed the canonical contribution from the base restricts trivially and the horizontal boundary is reduced on the smooth generic fibre in characteristic zero. The nonconstant map $y$ has at least one zero and one pole on each component. Hence the component has genus zero and just two boundary points. In a parameter $z$ putting these at zero and infinity, $y=\lambda z^m$ for $m>0$, and $x$ is a Laurent polynomial in $z$ since it has no other poles. All coefficients and the parametrization are defined over a fixed finite extension of $K$.

To specialize, pass to the corresponding finite cover of an open of $B$ and a component dominating the total space. On a dense open the identities specialize at lifts of bounded degree, and all nonzero coefficients, including $\lambda$, have height $o(T)$ by root height bounds over $K$. The open can be enforced downstairs by genericity since the cover is generically finite. At a place above 2, normalized by $v_2(2)=1$, we have $v_2(z)=-T/m+o(T)$. A positive highest power of $z$ would give $x$ negative valuation by unique dominance. At 3 we have $v_3(z)=T/m+o(T)$, excluding a negative lowest power by the same reasoning. Thus $h(x)=o(T)$, impossible since $x\ge7\beta^T$. This proves the claim.

## A height with two independent choices at each prime

The full variety is now a product over the offset variety with the two free variables $x,y$. Resolve with the zero and pole supports of the $u_i$, $y$, all $U_i,V_i$ as reduced normal crossings boundary. Put $\omega=\bigwedge_i d\log u_i$. Wedge it with the logarithmic differentials of each pair
$$
 (y,U_i),\quad (y,V_j),\quad (U_i,V_j)
$$
for all indicated choices. In units of $\omega\wedge dx\wedge dy$, their coordinates up to signs are
$$
 \frac{1}{yU_i},\qquad\frac{1}{yV_j},\qquad\frac{7}{U_iV_j}.
$$
Indeed $dc_i$ wedges to zero with $\omega$. Rescale the last family by $1/7$. The projective height $h_*$ of the resulting reciprocal products is at most the log canonical height plus a constant by section height comparison. At good primes other than 2 and 3 the count is at most the prime count for $P_S$ plus contributions from the small base coordinates. Genericity and Theorem A give
$$
 h_*\le\log\rho(P_S)+o(T).
$$

At primes $p>3$, the local maximum gives exactly $\log(L_QL_D)$ in total since $y$ is a unit and all $U_i,V_j$ are integral there. At 2 the maximum contributes $R-T$ because $v_2(U_s)=s+r_s-T$, $v_2(y)=v_2(V_s)=-T$. At 3 the contribution is $b(T+H)$ because $v_3(U_s)=v_3(V_s)=T-s$. At infinity the minimum denominator in absolute value is $yV_T$ or $yV_i$ for the smallest $V_i$, since $U_i>7y$ and $0<V_i<y$. Thus exactly
$$
 h_*=\log(L_QL_D)+R-\alpha T+bH-\log\min_i(Y_i-7).
$$
Combining with the upper estimate and the pairwise gcd cost proves the stronger (1), contradicting the alleged sequence.

## Consequences for a first failure

Suppose the first failure is in the zero run starting at $T$. Then $r_T\ge 1+3E_T-T$. For **any fixed number** of preceding indices inside $[T-o(T),T)$ we obtain
$$
 \log(P_S^{(6)}/\rho(P_S))\le bT-3E_T-1+o(T).
$$
This charges repeated factors within or between both lists. It is a necessary condition and the asymptotic notation does not provide a numerical cutoff.

There is also a global consequence. For each fixed $\epsilon>0$, at most $O_\epsilon(1)$ indices $s\in[X,2X]$ have
$$
 \log\rho(Q_sD_s)<(b+\alpha-\epsilon)s.
$$
Otherwise take a fixed $k>2\alpha/\epsilon$ and choose $k$ such indices of span $o(X)$ along a sequence of dyadic ranges with unbounded counts (partition the ranges into a growing number of equal boxes). Their product radical is at most the product of their radicals, contradicting (2) since $s=T-o(T)$. This is a statement about the single orbit. Neither it nor (1) supplies a lower bound on the prime losses large enough to rule out a failure.

## Both initial endpoints at once

The same estimate holds with the stronger product
$$
 P'_S=\prod_{s\in S} Q_s D_s (3^s-D_s).
$$
In particular
$$
 \boxed{\log\rho(P'_S)\ge [k(2b+\alpha)-\alpha]T-o_k(T).} \tag{3}
$$
The third factor equals $8\cdot 3^s-2^s Q_s$. It is coprime to 3, and has 2-adic order 3 for $s>3$. Its size is comparable to $3^s$ uniformly for large $s$: the first even shifted input occurs at index 3, after which the upper endpoint of the nested interval has decreased by a fixed positive amount. Hence the same equivalence with the excess bound holds.

Add the third family $W_s=U_s-8y$ to the boundary. Use all pairs of different slopes and all pairs with $y$. The wedge determinants between slopes are nonzero constants that we divide out, leaving projective entries $1/(AB)$ for those pairs. At 2 the contribution is at least $R-T$, at 3 at least $b(T+H)$ and at infinity at least $-2\alpha T$ by keeping the old entries.

For a prime $p>3$ let $m_0,m_7,m_8$ be the maxima of its valuations in the three families. The new local contribution divided by $\log p$ is the sum of the two largest of these three nonnegative integers. The omitted minimum costs only $O_k(H+1)$ bits over all primes. To see this, choose indices $i,j,l$ attaining the three maxima. The minimum is bounded by the valuation of
$$
 U_i-8V_j+7W_l=c_i-8c_j+7c_l.
$$
Unless all indices agree, this is nonzero. Indeed it equals $U_i-8U_j+7U_l$ and $v_3(U_s)=T-s$ are distinct. Even when two indices coincide the combined coefficients are units at 3. The rational on the right has height $O(H+1)$, so summing over at most $k^3$ choices proves the assertion. If all indices agree the minimum is zero because $V_j-W_j=y$ is a unit. Within the third family the lcm comparison also holds by the same pairwise subtraction. Thus all local losses are $o(T)$ and the proof goes through. This gives the first-failure inequality above with $P'_S$ in place of $P_S$ and the dyadic conclusion with $2b+\alpha$ in place of $b+\alpha$.

The [integer and rational checker](check_local_pencils.py) verifies the two-family height identity, the two lcm comparisons and the three-family local loss formula. These finite checks are independent of the geometric assumption.

The checker passed 5,434 samples of up to five indices through time 40. An earlier run extended beyond the final sample in 919 cases, and 1,975 samples incurred a nonzero three-family prime loss.
