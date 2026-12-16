# Singular rational endpoint formulas and the cost of their denominators

This argument is conditional on the rational case of [Theorem A of the December Vojta manuscript](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L239-L251). I have not audited that theorem. It also uses [pair escape](pair_escape.md) and the [algebraic-limit argument](surface.md), based on the classical [p-adic Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1). The proof below is for review.

## Result

Put $a=2/3$, $b=\log_2 3$, $\alpha=b-1$, $d_0=7$, $2d_{l+1}=3d_l+w_l$, $w_l=d_l\bmod2$ and $U_l=a^l d_l$. For $0<i<j<N$ with $w_i=w_j=1$, write
$$
 X=U_i,\quad Y=U_j,\quad Z=U_N,\quad B=Y-X,\quad C=Z-Y .
$$
Fix a reduced rational formula $R=P/D$ in $X,Y$ over the rationals. Assume the leading coefficient of $D$ **as a polynomial in $Y$** is a nonzero constant or a nonzero constant times $X$. Then
$$
 \boxed{Z=R(X,Y)\quad\Longrightarrow\quad \min(i,j-i)\le M_R.}
$$
No regularity at the origin is required. For example this covers a denominator $(Y-X^2)^m$ for every fixed $m$, including when both numerator and denominator vanish at the origin. The previous [surface theorem](surface.md) still applies separately to denominators nonzero at the origin. More generally the proof works for leading coefficient proportional to $X^\ell$ when $0\le\ell<s$, where $s$ is the order of $R-Y$ along $Y=X$. In particular the constant can depend on the whole formula.

## 1. Set-up and the need to count poles

Suppose $i,j-i\to\infty$ along a sequence of equalities. By pair escape the samples $(X,Y)$ are eventually outside each fixed proper algebraic set, also over a fixed number field by conjugation. The case of an algebraic real limit $\kappa=\lim U_l$ is already excluded by [sections 3 and the final section of the surface proof](surface.md). That argument for algebraic limit uses only the rational graph, not regularity at the origin. In the equal-weight case $C$ becomes a rational function of $B$ alone whose order at zero is positive because $C\to0$.

Thus take $\kappa$ transcendental. A factor $Y-X$ in $D$ is impossible, since then $P(\kappa,\kappa)\ne0$ and $Z$ would be unbounded. The difference $R-Y$ is nonzero and vanishes to a positive integral order $s$ along the diagonal. Indeed it tends to zero and any nonzero polynomial restricted to the diagonal which is not identically zero there has nonzero value at $\kappa$. The real bounds $a^i/3\le B\le a^i$ and $a^j/3\le C\le a^j$ yield
$$
 j=si+O(1),\qquad s\ge2.
$$
With constant rescaling write
$$
 D=X^\ell Q(X,Y),\quad P=Y X^\ell Q+B^s H(X,Y),\quad Q\text{ monic in }Y,\quad d=\deg_Y Q.
$$
Here $H$ is polynomial. If $\deg_Y D=0$, take $Q=1$. We always assume $\ell<s$.

Let $I,J,K$ be one plus the last one before $i,j,N$ respectively. The exact reduced denominators of $X,Y,Z$ are $3^I,3^J,3^K$, with $I\le i<J\le j<K\le N$. We have $v_2(X)=v_2(B)=i$, $v_2(Y)=v_2(C)=j$, $v_2(Z)\ge N$. Also $v_3(B)=-J$, $v_3(C)=-K$. Since $Z$ is a fixed rational function of $X,Y$, $N\le h(Z)+O(1)=O(i)$ by the numerator divisibility and bounded real sizes. All little-oh errors below are relative to $i$.

If $d=0$, the derivative of $Z=X+B+B^s H(X,X+B)/X^\ell$ with $B$ held fixed is a 2-adic unit eventually. In fact $v_2(H)=\ell i+O(1)$ from $v_2(C)=j$. The two correction terms have orders at least $(s-\ell)i-O(1)$ and $(s-1)i-O(1)$. Thus the [surface estimate (1)](surface.md) applies using $A_1(X,0)=X^\ell$ and $W=C/B^s$, with no need for the coefficient to be nonzero at zero once the derivative and $j=si+O(1)$ are known. Its product-formula step gives $N\le bK/s+o(i)$, impossible.

## 2. A forced equality of local derivative bounds for $d\ge1$

Write $Q_l=\partial_Y^l Q$, including $Q_0=Q$ and $Q_d=d!$. For a prime $p$ write $v_p(p)=1$. Define
$$
 r=v_2(Q)/d,\qquad L=-v_3(Q)/d.
$$
Both can vary with the sample. We prove
$$
 I=i+o(i),\quad r\ge j-o(i),\quad L\le J+o(i),\quad r\le bL+O(1), \tag{1}
$$
and for every fixed polynomial $F$ of positive $Y$-degree
$$
 v_2(F)-v_2(F_Y)\le r+o(i),\qquad
 v_3(F)-v_3(F_Y)\le -L+o(i). \tag{2}
$$
In particular we may use these bounds for all nonconstant derivative steps of $P,Q,H$. The assertions about $o(i)$ are for each fixed finite list.

Use $\omega=dX\wedge dY$ as a rational section on the same type of log resolution as in [the surface estimate](surface.md), here on a compactification of the $(X,Y)$ plane. Resolve the two coordinate maps and take reduced normal crossings boundary containing zeros and poles of $X,Y,B,Q_l$ and every polynomial in the finite list. Also include fibers $X=c$ for the roots of the nonzero resultant $\operatorname{Res}_Y(P,Q)$, using the union over conjugates. Coprimality over $\mathbb Q(X)$ ensures the resultant is nonzero. Take $S$ containing infinity, 2, 3 and the finitely many bad primes for the model, denominators, leading constants, splitting field and factorials. By Vojta and genericity, the sum of local negative logs of the norm of $\omega$, minus truncated contacts outside $S$, is at most $o(i)$. Indeed the ample heights are $O(i)$ by rational inversion on an open, and any fixed positive tolerance can be used.

At any finite place the identity
$$
 \omega=(X-c)\frac{F}{F_Y}\ d\log(X-c)\wedge d\log F
$$
bounds the local contribution from below by $(v_p(X-c)+v_p(F)-v_p(F_Y))\log_2 p$ before truncation, up to fixed local errors at $S$. Here $c=0$ is always allowed. Logarithmic wedges are regular and integral at good places. Use the maximum over $F=Q_0,\ldots,Q_{d-1}$. The average of their valuation differences telescopes to $(v_p(Q)-v_p(d!))/d$.

At $p\notin S$ where $v_p(Q)>0$, the equality $P=ZX^\ell Q$ implies that $P$ vanishes modulo $p$ too. Hence $X$ reduces to a resultant root $c$, with $v_p(X-c)\ge1$ in an unramified splitting field at a place over $p$. This pays the single truncated contact, leaving at least $v_p(Q)/d$ in valuation units. At other good primes $\omega$ is an ordinary regular differential at the reduction and pays every single truncated contact as a log section. At finite places of $S$ other than 2 and 3 use $c=0$ and $v_p(X)\ge0$.

At 2 and 3 the averaged bounds are $i+r$ and $b(-I-L)$ respectively up to fixed errors. At infinity use $\omega=XB\,d\log X\wedge d\log B$ to get $\alpha i-O(1)$. Since $Q(\kappa,\kappa)\ne0$, the product formula cancels all terms involving $v_p(Q)/d$ up to $O(1)$. The total lower bound is therefore
$$
 b(i-I)-O(1).
$$
It is nonnegative up to bounded error. This proves $I=i+o(i)$, and no individual local bound can improve by a positive multiple of $i$. Taking $F=Y$ gives the first two bounds on $r,L$, and arbitrary $F$ gives (2). The product formula and bounded denominators away from 3 give $r\le bL+O(1)$. This proves (1).

## 3. Transferring weights from 2 to 3

The key is a single polynomial center for the Taylor expansions. Since the $d$ successive valuation differences for $Q$ average to $r+O(1)$ and $-L+O(1)$, (2) forces each to equal the average up to $o(i)$. Thus
$$
 T=Q_{d-1}/d!=Y+f(X)
$$
has $v_2(T)=r+o(i)$ and $v_3(T)=-L+o(i)$ for a fixed polynomial $f$. For $H=\sum_l h_l(X)T^l$, (2) at consecutive derivatives and Taylor expansion about the sample give
$$
 v_2(h_l(X))\ge v_2(H)-lr-o(i),\qquad
 v_3(h_l(X))\ge v_3(H)+lL-o(i).
$$
Indeed the term from derivative number $u\ge l$ contains $T^{u-l}$ times a fixed nonzero rational coefficient. At 3 at least one bound is an equality up to $o(i)$ by evaluating the expansion back at $T$.

From $C=B^s H/(X^\ell Q)$ we have $v_2(H)=dr+\ell i+O(1)$. Every nonzero $h_l$ has $v_2(h_l(X))=i\operatorname{ord}_0 h_l+O(1)$ and $-v_3(h_l(X))=I\deg h_l+O(1)$ by dominance. Consequently
$$
 -v_3(H)=\max_l(I\deg h_l+lL)+o(i)
 \ \ge\ dL+\ell i L/r-o(i). \tag{3}
$$
To see the inequality, use $I/i=1+o(1)$ and $0<L/r\le1+o(1)$ from (1) to bound $I\deg h_l$ below by $(L/r)v_2(h_l(X))-o(i)$. This works for every nonzero coefficient, including a constant.

## 4. Incompatible endpoint bounds

Take the Taylor coefficient of degree $d+1$ of $P$ at the sample $Y$, with $X$ fixed. The first summand $YX^\ell Q$ contributes exactly $X^\ell$. In $B^s H$, the term differentiating $B^s$ zero times has valuation at least $si-O(1)$. For $u\ge1$ derivatives on $B^s$ the order is at least
$$
 (s-u)i+\ell i+(u-1)r-o(i)
$$
by (2) on $H$. Zero terms are discarded. Since $s\ge2$, $r\ge si-o(i)$ and $\ell<s$, the coefficient has order exactly $\ell i$ eventually. Hence (2) applied successively to $P$ gives
$$
 N+\ell i+dr\le v_2(P)\le \ell i+(d+1)r+o(i),\qquad N\le r+o(i).
$$
At 3, (3) instead gives
$$
 K=sJ-v_3(H)-\ell I-dL
 \ge sJ-\ell i(1-1/b)-o(i).
$$
These bounds contradict $K\le N\le r+o(i)\le bJ+o(i)$ since $J>i$ and
$$
 s-b-(s-1)(1-1/b)=1-b+(s-1)/b>0
$$
for every integer $s\ge2$. This proves the result.

## Verification and limits

[The finite checker](check_denominator.py) tests 720 Taylor coefficients, 1,080 weighted 3-adic expansions and 288 derivative telescoping examples. These checks do not verify the geometric input or prove the asymptotic steps. The proof still allows other leading coefficients and surfaces nonlinear in $Z$. It imposes no uniform bound in the degree of an exceptional set and does not settle Antihydra.
