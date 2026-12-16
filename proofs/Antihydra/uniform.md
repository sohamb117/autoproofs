# An explicit cutoff without exceptional surfaces

Research draft. The external input is the [published EffectiveSubspace statement](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/logs/EffectiveSubspace.lean) of Alpöge, Anonymous and Claude. [MIT's checks](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#EffectiveSubspaceProved) report a pass. I use its rational specialization below, subject to the accuracy of this translation. I have not verified the Lean proof myself. This route does not require the proposed geometric argument in [effective_rows.md](effective_rows.md).

For the shifted orbit $d_0=7$, $2d_{i+1}=3d_i+w_i$, $w_i=d_i\bmod2$, let $P_N(m)$ be the number of distinct length-$m$ factors in the first $N$ digits. Write $b=\log_2 3$, $a=2/3$, $\alpha=b-1$. The following are consequences of the argument below.

* For every fixed $q$, the first $qm$ bits in $q$ consecutive rows have rational rank modulo constants at least $\lceil q/b\rceil$ above an explicit cutoff. In particular the five-row rank is at least four for $m>2^{2^{22000}}$.
* For fixed $0<\eta<1/b$, the rank is at least $(1/b-\eta)q$ for **every** sufficiently large $m$ and all $1\le q\le c_\eta\sqrt{\ln\ln m/\ln\ln\ln m}$.
* For $K=\lfloor c\,\ln\ln\ln m/\ln\ln\ln\ln m\rfloor$ and every sufficiently large $m$,
$$
 P_{12Km}(m)>Km.
$$
Here $c,c_\eta>0$ may be taken sufficiently small and effective. The new quantifier is all lengths. [The earlier interval argument](scales.md) controlled a density-one set of dyadic indices. None of these claims rules out an individual prefix with only one-third ones.

## The external input and normalization

Write $h_2$ for logarithmic projective height in bits and measure the affine height of a form by adjoining a 1. Specialize the published statement to $\mathbb Q$, dimension $r\ge2$, $T=\{2,3\}$, with two frames of rational forms chosen from a list of size $R=2r$, one at infinity and 3 and the other at 2. Put
$$
 J(D,t)=(16(3D+1))^{3D+70}2^7(t+1)^6(1+\lfloor\log_2(2(t+1))\rfloor)^7 .
$$
For $r\le D$ the published singleBound is at most $2^{J(D,t)}$. If the largest affine form height in bits is at most $A$, it suffices to have
$$
 h_2(z)>2^{J(D,t)}(A+5),\qquad
 \prod_{v=\infty,2,3}\prod_{i=1}^r
 \frac{|L_{vi}(z)|_v}{\|z\|_v}
 \le 2^{-(r+1/(t+1))h_2(z)} .
$$
Indeed $(1+\ln6)/\ln2<5$. Then there is a nonzero primitive integral relation on $z$ with maximum coefficient at most $2^{4^r(r+1)^2(2+A)}$. Here the conclusion uses projective height, so clearing denominators and removing the gcd gives this bound.

## Linear descent

Use the level setup of [section 1 of scales.md](scales.md), including its equation (2). Specifically $X_{uj}=a^{e_u}t_j$, with $0=e_0<\cdots<e_{L-1}\le DN$, $t_0=1$, $|t_j|\le1$, $3^{l_j}t_j$ integral, $l_0=0$, $l_j\le N$. The dimension $(k+1)L$ is at most $D\ge100$. At each $u\in U$ we have a form $F_u$ with leading coordinate $X_{u0}$ of coefficient 1 and other terms from the same or later levels, satisfying
$$
 |F_u(X)|_\infty\ge a^{e_u},\quad |F_u(X)|_2\le2^{-e_u-N},
 \quad bL\sum_j l_j-|U|N\le-\sigma LN,\qquad 0<\sigma<1 .
$$
Let $B\ge1$ bound all original affine form heights in bits. Set
$$
 t=\lceil4D/\sigma\rceil,\quad A_* = 2^{10D^2}(B+10D),\quad
 C=2^{J(D,t)+2}(A_*+5).
$$
**Lemma.** If all adjacent gaps satisfy $\alpha(e_{u+1}-e_u)> 3 A_*$, then $N\le C$.

Assume $N>C$. Parametrize the current subspace containing $X$ by $X=Mz$ where $z$ is a subset of its coordinates including $X_{00}=1$. Initially $M=I$. Track a common positive denominator and all matrix numerators of absolute value at most $2^H$, initially $H=0$. At any stage after at most $D$ eliminations we use
$$
 A=B+H+\lceil\log_2 D\rceil+1\le A_* .
$$
This bounds the affine height of every restricted original form by matrix multiplication. The induction on $H$ is supplied below.

On this subspace neither $X_{u0}$ nor $F_u$ can lie in the span of coordinates from later levels. If it did, choose independent later coordinates spanning that space of later coordinates. A nonsingular square minor of their rows in $M$ expresses the functional in them. After multiplying all rows by the common denominator and the functional by its own original coefficient denominator, Cramer's rule bounds each coefficient in absolute value by $D!2^{D H+B+\lceil\log_2 D\rceil}$. For this estimate one may use the actual stronger budget $D H+B+\lceil\log_2 D\rceil+\log_2(D!D)< 3A_*$ proved below. The sum evaluated at $X$ would be strictly smaller than $a^{e_u}$ by the gap. At the last level nonvanishing alone suffices.

Select a basis of restricted coordinate forms starting with the last level and working backwards, giving priority to $X_{u0}$ at every level. Use it at infinity and 3. At 2 follow the same procedure with $F_u$ in place of $X_{u0}$ for $u\in U$. The full suffix spans are identical by triangularity, so the number selected at every level agrees. All prescribed priority forms are retained by the preceding paragraph.

The product of unnormalized values across the three frames is at most
$$
 2^{bL\sum l_j-|U|N}\le2^{-\sigma LN}.
$$
Indeed each level's powers cancel by the equal basis counts, with a saving of $N$ bits for each replaced form at 2. Only the 3-adic coordinate forms cost $bl_j$ each. The vector $z$ has norm 1 outside the three places and $h_2(z)\le b(D+1)N$ by clearing denominators. Hence normalizing gives the required product inequality. Also $U$ is nonempty. For any selected $F_u$, the rational value is nonzero with 2-adic valuation at least $N$. Its affine height is at least $N$ and at most $h_2(z)+A+\log_2 D$ by the triangle inequality and $1\in z$. This proves the required lower height bound and excludes dimension one.

Apply the external input. In the resulting primitive relation eliminate any variable other than the constant with a nonzero coefficient. Such a variable exists because the constant evaluates to 1. The new parameter vector is again a subset containing 1. Substitution gives
$$
 H_{\rm new}\le H+4^D(D+1)^2(2+A)+1.
$$
In fact the common denominator is multiplied by the pivot and each numerator is a difference of two products. Thus $H+B+10D$ increases by a factor at most $2^{4D}$ per step for $D\ge100$. Consequently $H+B+10D\le2^{4D^2}(B+10D)$, proving both budgets used above. Dimension strictly decreases, a contradiction. This proof imposes no nonsingularity test on polynomial relations among the $t_j$.

## Rows

Take $q\ge1$, $0\le k_0<q/b$ an integer, $\gamma=1-bk_0/q$, $L>q/\gamma$ an integer and $0<\sigma\le\gamma-q/L$, $\sigma<1$. Use
$$
 D=\max(100,(k_0+1)L),\qquad B=20(q+1)^3 .
$$
Then for $m>C$ the rank exceeds $k_0$. Indeed, for $m\ge4$ the first row is nonconstant. If the rank is $k\le k_0$, take a basis of the rows modulo constants beginning with the first row. Use $T(W)=\sum_i W_i a^i/3$ for each basis row, with $l_j=m$. An invertible $(k+1)$-row binary minor yields a common denominator and numerators at most $(k+1)!$ for all representations by Cramer's rule. The all-ones row maps to $1-y$, $y=a^m$. Thus
$$
 F=7+\sum_{i=0}^{q-1} y^i T(W_i)=a^{qm}d_{qm}.
$$
Use the $L$ levels $e_u=um$ with $N=qm$. For $0\le u<L-q$ expand $y^uF/7$ in the coordinates. The first row is a basis row so its constant coefficient is zero. This gives the prescribed leading term. Clearing $7$ times the minor bounds the absolute numerators by $(7+2q)(q+1)!$, more than covered by $B$. The saving is at least $\sigma LN$. Since $\alpha>1/2$ the gaps meet the hypothesis for $m>C$, a contradiction.

For $q=5,k_0=3$, use $L=105,\sigma=1/1000$ since $b<1.585$ (equivalently $3^{200}<2^{317}$). Thus $D=420$ and $J(D,t)$ has 19,182 bits. The claimed threshold follows even with 19,183 in place of 22,000. For general fixed $q$ take $k_0=\lceil q/b\rceil-1$. For the growing range choose $k_0=\lfloor(1/b-\eta)q\rfloor$, $L=\lceil2q/(b\eta)\rceil$, $\sigma=b\eta/2$. Then $D=O_\eta(q^2+1)$ and $\ln\ln C=O_\eta(q^2\ln(2q))$, giving the stated inversion.

## Arbitrary lengths and factor complexity

Use the parsing, tracing and clustering of [sections 3 and 4 of scales.md](scales.md) with $N=12Km$ and arbitrary integer $m$. In brief, if $P_N(m)\le Km$, the greedy parse leaves at most $Km+m$ uncovered digits. Trimming short displacements and subdividing yields at most $96K$ nonoverlapping copy pieces of total length at least $5N/8$. Trace their source endpoints back into the literal gaps. This leaves $k=O(K)$ elementary literal pieces with total length at most $3N/8$. Occurrence starts are subset sums of $r=O(K)$ displacements and gap lengths. Each is used once in the positive expansion of $7+T(W)$, with $t_j$ the corresponding elementary piece value.

In that construction keep $M=100(r+1)^2$, $D=\max(100,rM+1,2^r,(k+1)(M+1)^r)$, and $B_0=2^{100D^2}$. Fewer than $D$ consecutive gaps in the full sumset permit a choice $W=B_0^i$, $0\le i<D$, with no gap in $(W,B_0W]$. Each cluster has width at most $DW$ and successive cluster minima are separated by more than $B_0W$. For the two consecutive sumsets with cluster counts in ratio at most 1.5, the same translated forms have affine height at most $B=20D^2W$ bits, by the common denominator $7\cdot6^{DW}$. They retain at least two thirds of the levels as pivots. Hence $\sigma=.06$ works since $2/3-3b/8>.06$. The separation satisfies $\alpha B_0W>3A_*$ with this $B$.

It follows that $N\le C$, where $\log_2 W\le100D^3$ and $\ln\ln C=O(D\ln D)$. Since $D\le\exp(O(K\ln(2K)))$, this implies $\ln\ln\ln N\le O(K\ln(2K))$ for large $N$. Taking $K$ as in the introduction with sufficiently small $c$ contradicts $N\ge m$. This use of the earlier construction requires no enumeration of possible forms.

## Limitation

A prefix of length $N$ with $(N-1)/3$ ones need not repeat long factors or have small row rank. In particular the rank obstruction does not imply a digit-density bound. The critical five-row margin is $5-3b=\log_2(32/27)$, but only controls linearly dependent rows. The seed enters through the height and leading coefficient of $F/7$. Replacing 7 by a fixed positive $d$ requires accounting for its height and $v_2(d)$ and choosing a nonconstant first row at a length depending on $d$.

## A simultaneous adversarial test of the consequences

One can prove that even much stronger versions of both combinatorial conclusions above are compatible with first failure. Fix any finite binary prefix $P$ beginning with 1 whose score $3E_i-i$ never goes negative. This can include any already verified segment of the actual orbit. For all sufficiently large $N\equiv1\bmod 3$, there is an odd multiplier $a_N$ with $1\le a_N<2^N$ whose shifted orbit from $7a_N$ agrees with $P$, first fails at $N$, and has both properties below.

1. Every factor of length $m\ge\lceil30\log_2 N\rceil$ within the prefix of length $N$ occurs only once.
2. Every $q$ by $m$ consecutive row array anywhere in this prefix, with $qm\le N$, $q\le m/2$ and $m\ge\lceil30\log_2 N\rceil$, has full rational rank modulo the constants.

To see this, sample $N$ independent Bernoulli digits of mean $1/3$. Require $P$ followed by as many zeros as its terminal score. This has fixed positive probability, ends at score zero, and uses a multiple of three digits. For the remaining $3j+1$ digits require a first passage to $-1$ at the end. Its probability is
$$
 \frac1{3j+1}\binom{3j+1}j(1/3)^j(2/3)^{2j+1}\gg_P N^{-3/2}.
$$
Indeed for total score $-1$, the unique admissible cyclic start lies immediately after the first minimum among partial sums indexed $0,\ldots,3j$. The estimate follows from Stirling's formula.

For any two distinct starts, matching the next $m$ digits has probability at most $(2/3)^m$ even for overlaps, by exposing the later copy one bit at a time. It suffices to test the smallest length. For a fixed array expose the rows in order, starting with the all-ones row already in the span. At step $i$, $1\le i\le q$, the span has dimension at most $i$. There are at most $i$ pivot coordinates whose values determine the other coordinates of any row in that span. Conditional on these values, the probability that the new row is in the span is at most $(2/3)^{m-i}$. The union bound over starts, lengths, row counts and steps is at most
$$
 N^2(2/3)^{30\log_2 N}+N^4(2/3)^{15\log_2 N}=o(N^{-3/2}).
$$
Thus some admissible word has both properties.

Finally the word determines the residue
$$
 7a_N\equiv-\sum_{i<N}w_i2^i3^{-i-1}\pmod{2^N}.
$$
This congruence suffices by induction, reading parity then multiplying by 3, adding the digit and dividing by 2. Since $w_0=1$, the residue of the multiplier is odd. This keeps the recurrence exact. The multiplier varies with the word and the construction says nothing about whether it can be 1.

The test rules out an inference from high rank and absence of long repetitions alone, even with a fixed initial segment. It does not rule out using the arithmetic of the returned small hyperplanes in a different way.
