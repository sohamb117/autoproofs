# Eliminating every rational endpoint denominator that depends on the middle cut

Research argument conditional on [Theorem A of the December Vojta manuscript](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L239-L251). I have not independently audited the theorem. This extends [the derivative calculation](denominator.md) and uses its setup and the same classical Subspace Theorem inputs. No uniform or effective onset is claimed.

Let $d_0=7$, $2d_{l+1}=3d_l+w_l$, $w_l=d_l\bmod2$, $U_l=(2/3)^l d_l$. Choose $0<i<j<N$ with $w_i=w_j=1$. Put $X=U_i$, $Y=U_j$, $Z=U_N$, $B=Y-X$.

**Claim.** For coprime fixed polynomials $P,D\in\mathbb Q[X,Y]$ with $\deg_Y D>0$,
$$
 Z=P(X,Y)/D(X,Y)\quad\Longrightarrow\quad \min(i,j-i)\le M(P,D).
$$
This includes arbitrary factors depending only on $X$ alongside the factor depending on $Y$. A denominator depending exclusively on $X$ is outside this claim.

## 1. A nonconstant leading coefficient in the primitive part is impossible

Assume $i,j-i\to\infty$. Use the [setup in section 1](denominator.md) up to the factorization of $D$. In particular the samples are generic in the plane by pair escape, the real limit $\kappa$ may be taken transcendental by the algebraic-limit argument, $D(\kappa,\kappa)\ne0$ and $j=si+O(1)$ for an integer $s\ge2$. Put $b=\log_2 3$, $\alpha=b-1$. Use the exact denominator exponents $I,J,K$ there, so $I\le i<J\le j<K\le N=O(i)$ and $v_2(Z)\ge N$.

Write $D=V(X)Q(X,Y)$ with $Q$ primitive as a polynomial in $Y$, $d=\deg_Y Q\ge1$ and leading coefficient $A(X)$. Write $Q_l=\partial_Y^lQ$. Apply the [logarithmic differential argument of section 2](denominator.md) with $Q_d=d!A(X)$. As before, $p\mid Q$ at a good prime implies $p\mid P$ since $Z,V(X)$ are integral there. Thus the resultant fibers pay the truncated contact. At a prime where $Q$ is a unit, the averaged derivative difference is nonpositive and the ordinary differential pays the contact. In the product formula sum we can therefore still retain the full contribution $v_p(Q)/d$ for good primes. At 2 and 3 the averaged differences now use $(v_p(Q)-v_p(A))/d$ up to bounded errors. At the fixed remaining places use $XB\,d\log X\wedge d\log B$ or the derivative bound. For the latter, if $A$ is divisible at a fixed prime one must account for its valuation as follows.

At a fixed finite place $p>3$, primitive coefficients of $Q$ in $\mathbb Q[X]$ have gcd one, so a fixed combination is 1. Since $X,Y$ are integral, some $Q_l(X,Y)$ has valuation at most a fixed constant, by Taylor expansion back to zero. Average only up to that derivative. If $l=0$ the required bound is bounded above, and otherwise this gives at least $v_p(Q)/d-O(1)$. This handles even high divisibility of $A$ there.

The lower bound for the Vojta excess is consequently
$$
 b(i-I)+\frac{bI\deg A-i\operatorname{ord}_0 A}{d}-O(1).
$$
Here $I\to\infty$ by the numerator size of $X$. Since $d\ge1$, **one must also use primitivity at 2** to avoid a loss when $\deg A>d$. More explicitly at 2 one can use the same short average just used at fixed primes, giving at least $v_2(Q)/d-O(1)$ in place of the full average. Thus the improved lower bound is
$$
 b(i-I)+bI\deg A/d-O(1).
$$
Vojta bounds it by $o(i)$. Hence $I=i+o(i)$ and $A$ is constant. Normalize $Q$ to be monic.

## 2. Equalities at the two large places

Use the same resolution with any fixed additional list of polynomial divisors, including the nonzero derivatives of $P,Q$. The averaged lower bound is now $b(i-I)-O(1)$, so all improvements with nonnegative local gains together cost $o(i)$. Pass to limits
$$
 r=\lim v_2(Q)/(di),\qquad L=\lim -v_3(Q)/(di),\qquad
 n=\lim N/i,\qquad k=\lim K/i .
$$
By [the derivative inequalities (1) and (2)](denominator.md), valid unchanged since $V$ is integral away from fixed primes,
$$
 r\ge s\ge L>0,\qquad r\le bL,\qquad n\ge k.
$$
For $T=Q_{d-1}/d!=Y+f(X)$ we have $v_2(T)=ri+o(i)$ and $v_3(T)=-Li+o(i)$. For any fixed polynomial $F=\sum h_l(X)T^l$, Taylor expansion at the sample using the bounds on successive derivative differences gives for each nonzero coefficient
$$
 i\operatorname{ord}_0 h_l\ge v_2(F)-lri-o(i),\qquad
 i\deg h_l\le -v_3(F)-lLi+o(i). \tag{1}
$$
In the second estimate we used $I=i+o(i)$. Applied to a lower coefficient of $Q$ these require
$$
 (d-l)r\le\operatorname{ord}_0 h_l\le\deg h_l\le(d-l)L .
$$
Consequently either $Q=T^d$, or $r=L=s$ and $Q$ is weighted homogeneous in $X,Y$ of weights $1,s$. Indeed in the latter case $f$ is zero or a constant times $X^s$, by applying the real-place-independent valuation bounds to $T-Y$ at 2 and 3.

## 3. A root of the content forces a pure power

Suppose $V$ has a nonzero algebraic root and let $M(X)$ be its irreducible factor over the rationals. We show $Q=T^d$. Enlarge the boundary and fixed bad set as necessary to include fibers over roots $c$ of $M$ and horizontal lines through all roots of $P(c,Y)$. These specialized polynomials are nonzero by reducedness. Exclude finitely many primes so the roots are integral, the extensions unramified and the factorizations have good reduction. Include logarithmic wedges between their fibers. This enlargement is made before applying Vojta.

At a good prime with $m=v_p(M(X))>0$ we have $v_p(X-c)=m$ for a suitable conjugate and $Y$ reduces to one of the specified roots. The wedge for $X-c,Y-c'$ pays the truncated contact and leaves at least $m$. If $v_p(Q)=0$ this improves the baseline by $m$. Otherwise put $u=v_p(Q)/d$ and
$$
 E=\max_{0\le l<d}(v_p(Q_l)-v_p(Q_{l+1}))-u\ge0.
$$
The wedges for $X-c,Q_l$ give an improvement of at least $m-1+E$ over the baseline $u$. If $E>0$ it is at least $1/d$. If $E=0$ all the differences equal $u>0$, hence the reduction of $Q(c,Y)$ as a polynomial in $Y$ has a root of multiplicity $d$ at the sample. In the weighted homogeneous case with $c\ne0$, this is impossible away from finitely many primes unless $Q=T^d$. Indeed a nonzero lower coefficient in $T$ is a nonzero constant times a power of $c$. Thus for $Q\ne T^d$ each such good prime gains at least $m/d$.

At fixed primes $p>3$ use the wedge for $X-c,Q_l$ and average, gaining $v_p(M(X))-O(1)$ since $M$ is separable. At 2 the valuation of $M(X)$ is bounded. The product formula and $M(\kappa)\ne0$ give
$$
 \sum_{p>3} v_p(M(X))\log_2 p=bI\deg M+O(1).
$$
This contradicts the $o(i)$ improvement budget unless $Q=T^d$.

## 4. The constant Taylor coefficient in the pure power case

Suppose $Q=T^d$. Set $P_0(X)=P(X,-f(X))$, a nonzero polynomial by coprimality. We claim that at any nonzero root $c$ of $V$ of multiplicity $a$, $P_0$ has order at least $a+1$.

Use its factor $M$ and the same contact calculation. Good primes with $m>1$ have total $m\log p$ weight $o(i)$ by the gain $m-1$ or $m$. Those with $v_p(T)=0$ likewise have negligible weight. Fixed primes contribute $o(i)$ as above. At the remaining good primes put $u=v_p(T)\ge1$. For every nonzero successive derivative pair of $P$, the difference of valuations is at most $u$ apart from primes of total log weight $o(i)$, since a larger difference gains at least one using the wedge with $X-c$. Thus there exist good primes outside any fixed excluded list with $m=1$, $v_p(V)=a$ and all these inequalities. Taylor expansion from $T$ to zero then gives
$$
 v_p(P_0(X))\ge v_p(P(X,Y))\ge a+du\ge a+1.
$$
At good primes the left side equals the order at $c$ because $m=1$, after excluding primes of bad reduction for the fixed polynomial $P_0$. This proves the claim.

Now $P_0/V$ is a Laurent polynomial in $X$ with a zero at each nonzero root of $V$. Equation (1) applied to $P$ at $l=0$, using $P=ZVQ$, gives
$$
 n+dr\le\operatorname{ord}_0(P_0/V)\le\deg(P_0/V)\le k+dL,
$$
where degree denotes the largest Laurent exponent. Thus $r=L=s$, $n=k$ and $P_0/V$ is a monomial. This excludes every nonzero root of $V$.

## 5. Final contradiction

In all remaining cases $V$ is proportional to $X^e$, $r=L=s$, and $Q$ is weighted homogeneous of degree $ds$ (including $T^d$). For every nonzero Taylor coefficient $p_l(X)$ of $P$ in $T$, (1) yields
$$
 n+e+(d-l)s\le\operatorname{ord}_0 p_l\le\deg p_l\le k+e+(d-l)s.
$$
Hence $n=k$ and $P$ is weighted homogeneous of degree $n+e+ds$. It follows that $R=P/D$ satisfies $R(tX,t^sY)=t^n R(X,Y)$ for positive rational $t$. But $R(X,X)=X$ and $R_Y(X,X)=1$ as rational identities since $R-Y$ vanishes to order at least two on the diagonal. Thus $R_X(X,X)=0$. Weighted Euler differentiation on the diagonal gives $n=s$.

There is a further constraint here. For weight $s$, $R(X,Y)=X^s g(Y/X^s)$ for a rational function $g$. The diagonal forces $g(X^{1-s})=X^{1-s}$ identically. As $s>1$ this gives $g(t)=t$, so $R=Y$, contradicting $C>0$. This last step is necessary because $N/i$ and $j/i$ may have the same limit.

The proof leaves reduced denominators depending on $X$ alone and equations nonlinear in $Z$ untreated in general. It gives no uniform degree estimates and does not by itself prove survival.

## Finite checks

[The exact checker](check_mixed_poles.py) covers 1,008 primitive derivative examples, 7,956 local content contacts (867 with an improved derivative bound and 7,089 with the Taylor transfer), and 432 weighted diagonal evaluations. These test individual arithmetic implications. They do not verify Vojta, the geometric argument, or the asymptotic theorem.

An example outside this result is $R=Xt^m(m-(m-1)t+m^2(t-1)^2)$ with $t=Y/X$ and $m\ge2$. Here $R-Y=X(m^2-m(m-1)/2)(t-1)^2+O_m(X|t-1|^3)$, so the sign is also correct near the diagonal. It has $R(X,X)=X$ and $R_Y(X,X)=1$, and its denominator has degree zero in $Y$. The diagonal and first derivative identities alone cannot eliminate it. No claim of orbit realization is made.
