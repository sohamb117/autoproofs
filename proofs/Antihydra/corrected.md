# A correction for any fixed run count, and its removal for four runs

Research argument conditional on [Theorem A in the December Vojta manuscript](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L239-L251) and the [small-height argument](vojta.md) in this directory. The latter is my own draft and is a separate proof obligation. Neither has been independently audited here.

For each fixed $r\ge2$ and $\epsilon>0$, the proposed conclusion for the [primitive run tuple](higher_runs.md) is
$$
 \boxed{H_*\ \le C_{r,\epsilon}\,\gcd(u,v)\,\operatorname{rad}(6uv)^{1+\epsilon}.} \tag{1}
$$
For $r\le4$ one can omit the gcd. For every $r$ one can omit it on the orbit starting at 8 since $u=1$ for all prefixes with a switch. The [first failure examples](exception.md) show why dropping it on all starts is problematic.

## Proof of the corrected inequality

With notation as in the run identity put $a=s_1$, $b=s_{r-1}-a$, $c=n-s_{r-1}$, $X=3^a u$, $Y=2^c v$. Write $z_i=(2/3)^{s_i-a}$ and $L=\sum_{i=1}^{r-1}(c_{i+1}-c_i)z_i$, so
$$
 X-L=(2/3)^b Y,\qquad H_*=\max(3^b X,2^b Y).
$$
The integer $X$ is odd and $Y$ is prime to 3 by the junction equation (also when $b=0$). Consequently
$$
 h([X:X-L])=\log H_*-\log\gcd(u,v).
$$
Furthermore $\log H_*\ll_r\log X$. Indeed, starting at the first switch, each subsequent run length is at most the binary logarithm of the current input, since the nonzero shifted input is divisible by the corresponding power of two. The current input is at most $X+1$ initially and grows by at most $3/2$ per step. Iterating for a fixed number of runs proves the assertion.

It suffices to show
$$
 \log H_* - \log\gcd(u,v)\le \log\operatorname{rad}(6uv)+\eta\log H_*+O_{r,\eta}(1)
 \tag{2}
$$
for arbitrarily small $\eta>0$. To absorb the error **without raising the gcd to a higher power**, first note that $\gcd(u,v)$ divides $3^b L$, a nonzero integer of magnitude at most $3^b$, by alternation. It also divides $X$. Hence $\gcd(u,v)^2\le 3^b X\le H_*$. The left side in (2) is at least half of $\log H_*$. Take $2\eta\le\epsilon/(1+\epsilon)$.

To prove (2), work by dimension descent in the coordinates $(X,z_2,\ldots,z_{r-1})$ in affine space times a torus. On any irreducible subvariety it suffices to treat a dense open, passing the remainder to lower dimensions. On the projected variety of $z$ choose a transcendence basis from the coordinates. If $X$ is algebraic over the projection, the small-height lemma applied to the integer $X$ with scale $1+\log H_*$ gives $\log X\le\delta\log H_*+O_\delta(1)$ on a dense open for each $\delta>0$. Taking $\delta$ small in terms of $r$ bounds the heights there.

Otherwise the variety is a product of the projection and an affine line. Resolve a projective compactification on which the torus coordinate maps, $X$ and $X-L$ extend to projective lines. Take as reduced normal crossings boundary the union of their zero and pole supports. With $\omega$ the wedge of logarithmic differentials of the chosen basis, the two top forms
$$
 \omega\wedge d\log X,\qquad \omega\wedge d\log(X-L)
$$
are global log canonical sections. Their ratio gives the preceding projective height, since $\omega\wedge dL=0$. The height of the values of any such list of sections is bounded by the log canonical height plus a constant off the common zeros, by the local section norm bounds. Outside a fixed finite set including 2 and 3, the torus coordinates are units and a boundary contact requires a prime dividing $uv$. This follows after spreading out the coordinate maps and their zero and pole divisors. The truncated count is thus at most $\log\operatorname{rad}(6uv)+O(1)$. An ample height on the resolution is $O(1+\log H_*)$ on an open via the rational inverse, and the discriminant term is constant for rational points. Theorem A gives (2).

## Why four runs need no correction

For $r=4$, up to sign $L=1-z_2+z_3$. If the projection is two-dimensional, add the log canonical sections obtained by wedging $d\log X$ and $d\log(X-L)$ with either one of the two base logarithmic differentials. Relative to the common factor $\omega\wedge dX/(X(X-L))$, these supply the two Euler derivatives of $L$, up to sign. The resulting list spans $X,1,z_2,z_3$ and gives height $\log H_*+O(1)$ since clearing denominators gives both $3^b$ and $2^b$. If the projection is a point, the gcd is bounded. The algebraic case is already treated.

On a projected curve, a fixed polynomial relation between $z_2,z_3$ forces the exponent pair onto finitely many affine integer lines. Indeed two terms in the relation must tie for lowest 2-adic valuation, and their exponent difference is fixed. Restrict to each infinite ray, parametrizing
$$
 z_2=Ct^p,\qquad z_3=Dt^q,\qquad t=(2/3)^j,\qquad 0\le p\le q,\quad q>0,
$$
with coprime $p,q$ and $C,D$ integral powers of $2/3$ (signed exponents allowed). Use the primitive direction of the integer line. This is a torus parametrization with rational inverse by Bézout. The new log canonical section $d\log X\wedge d\log(X-L)$ supplies $tL'(t)$, giving coordinates $[X:L:tL']$.

The polynomial $1-Ct^p+Dt^q$ has no repeated nonzero root. The cases $p=0$ and $p=q$ reduce to binomials with nonzero coefficients by strict ordering of the switches. For $0<p<q$, a repeated root would force
$$
 C^q/D^p=q^q/(p^p(q-p)^{q-p})>1.
$$
The left side is an integral power of $2/3$. The right fraction is reduced, so $q=3^l$ and the two denominator bases are powers of 2. Coprimality makes them $1,2^h$ with $h\ge1$. The valuations require $lq=h2^h$, impossible since $q=1+2^h$ would divide $h$.

Thus a polynomial Bézout identity bounds the common prime factors with multiplicity of $L$ and $tL'$ outside 2 and 3, after clearing fixed denominators, since $t$ is a unit there. At 2 the coordinate $X$ is odd. At 3 the coordinate $3^bL$ is a unit by the unique last term. After multiplying all coordinates by $3^b$ and a fixed denominator, their gcd is bounded and the first coordinate alone has magnitude at least $3^b X$. This gives $\log H_*+O(1)$ as a lower bound and proves the uncorrected claim. The cases of two and three runs follow from the constant projection argument and the earlier three-run proof.

## The seed and the unresolved growth rate

For a prefix starting at 8, $a=3$, $X=27$, and no prime divides both endpoints. But for fixed $r$ there are only finitely many such prefixes, so even an effective (1) gives no density theorem by itself. At first failure the switch count can approach twice the even count. An estimate that charges only for even positions would retain more information. See the last sections of [the run analysis](higher_runs.md) for the quantitative target. The finite-dimensional argument here provides no such rate.

[Shared-prime refinement](shared_primes.md) proposes replacing the gcd by its quotient by its radical, and proves a sharpness result without the geometric hypotheses.
