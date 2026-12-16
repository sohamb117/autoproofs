# A sharp one-frequency obstruction to Antihydra failure

An elementary reduction. It needs neither a prime distribution assumption nor a zero-location theorem. It isolates a real exponential sum at one fixed phase. The bound on that sum for the infinite orbit is open. No claim of priority is intended.

## Statement

Let $d_0=7$, $2d_{i+1}=3d_i+w_i$, $w_i=d_i\bmod2$, $\beta=3/2$. Put
$$
 K=\lim_{i\to\infty}\beta^{-i}d_i=7.8641772620566\ldots,\qquad
 f(y)=\cos(\pi y)+\tfrac54\sin(\pi y),\qquad
 \theta=\frac{1+\sqrt5}{6}=.5393446629\ldots .
$$
One can specify $K$ without a digit count. It is the unique number in $[7,8)$ whose multiples $K\beta^i$ avoid the open intervals of radius $1/3$ about odd integers for every $i\ge0$. Indeed for an even integer part the fractional part is at most $2/3$, and for an odd part it is at least $1/3$. The even case at exactly $2/3$ would next hit an odd integer, impossible. Thus successive integer parts follow the displayed recurrence. Existence also follows from the convergent series below.

**Necessary condition.** At a first failure $N$ every suffix of length $1\le h\le N$ satisfies
$$
 \boxed{\displaystyle
 \sum_{i=N-h}^{N-1} f(K\beta^i)>\theta h-7.} \tag{1}
$$
In particular it suffices to prove a single upper bound of $.539h-7$ for some suffix at each remaining candidate $N\equiv1\pmod3$. One choice worth testing is $h=\lceil N/2\rceil$. The fixed sum has no digit indicators, extra frequencies or truncation parameters.

## A local inequality with optimal linear coefficient

Write $q_i=K\beta^i-d_i=\sum_{r\ge0}(2/3)^r w_{i+r}/3$. Both digits recur, since an eventual constant word would require $d_i$ or $d_i+1$ divisible by arbitrarily large powers of two. Thus $0<q_i<1$ and $3q_i=w_i+2q_{i+1}$. In particular $f(K\beta^i)=f(w_i+q_i)$.

Put $c=\cos(2\pi/5)=(\sqrt5-1)/4$, $s=\sin(2\pi/5)$, $k=5/4$, $\lambda=2-2c=(5-\sqrt5)/2$. Define a cubic
$$
 F(t)=A(2t-1)+B(2t-1)^2+C(2t-1)^3,
$$
$$
 B=\pi s/2,\qquad C=\tfrac{25}2\big[-\pi kc+\tfrac52(c+ks-1)\big],
 \qquad A=-\pi kc-3C/25.
$$
For $w=0,1$, $0\le t\le1$, $u=(w+2t)/3$, the claim is
$$
 G_w(t):=f(w+u)+\lambda w-1-F(u)+F(t)\ge0. \tag{2}
$$

The constants enforce $G_0(0)=0$, $G_0(3/5)=G_0'(3/5)=0$ and $G_1(2/5)=G_1'(2/5)=0$ by substitution. For clarity $-1.261<A<-1.260$, $1.493<B<1.495$ and $.388<C<.390$, using $3.1415926<\pi<3.1415927$ and $s=\sqrt{1-c^2}$.

For zero, with $v=2\pi t/3$ and $\omega=2\pi/3$,
$$
 G_0'''(t)=48(1-8/27)C+\omega^3(\sin v-k\cos v)>0
$$
because $\sin v\ge0$ and $48(19/27)\cdot .388>\omega^3 k$. Hermite interpolation at 0 and the double node $3/5$ gives $G_0(t)=G_0'''(\xi)t(t-3/5)^2/6$ away from the nodes.

For one,
$$
 G_1''(t)=40B/9+24C\left[(2t-1)-4(4t-1)/27\right]
 -\omega^2 f((4+2t)/3).
$$
The affine part is increasing. It is above $-1.35$ at zero, above $3.8$ at $1/2$ and above $5.4$ at $3/5$. The function $f$ increases from $4/3$ to 2 in its argument, as $-\sin(\pi y)+k\cos(\pi y)>0$ there. On $[0,1/2]$ in $t$ it is at most $f(5/3)<-.58$. On $[1/2,3/5]$ it is negative, and thereafter it is at most 1. Hence $G_1''>0$ everywhere, which proves (2) by the double zero.

The coefficient $\lambda$ cannot be decreased with the same constant 1 and any bounded potential. In the two-cycle of the tail recursion the pairs $(w,t)$ are $(0,3/5),(1,2/5)$. The harmonic values add to $2c$ and the potential cancels. More generally replacing $5/4$ by any sine coefficient does not change this obstruction.

## Summation, sharpness and the critical tilt

On $[j,N)$ write $h=N-j$, $e=\sum_{j\le i<N}w_i$, $S=\sum_{j\le i<N}f(K\beta^i)$. Summing (2) gives
$$
 S\ge h-\lambda e+F(q_j)-F(q_N). \tag{3}
$$
The potential difference has magnitude below $2(1.261+1.495+.390)<7$. At first failure $3e\le h-1$ for every suffix by subtracting the earlier nonnegative balance. Substitution gives (1), since $1-\lambda/3=\theta$.

Even the leading constant in (1) is sharp over arbitrary first-failure words. Take $(10)^m0^{m+1}$, which first fails at $3m+1$. Its first $2m$ terms of the harmonic sum differ from the alternating-cycle sum by $O(1)$ by the geometric contraction of tails and $|f'|<5.1$. Its remaining terms give $m+1+O(1)$ by comparison with the zero tail. Thus its mean tends to $(2c+1)/3=\theta$. These words are realizable by positive odd starts, since each prescribed length-$n$ word fixes a unique residue modulo $2^n$ by the affine recurrence. This is a sharpness statement across varying starts, with no assertion of such a sequence for seven.

For the suggested weights $4/3,2/3$ let $W=(4/3)^h2^{-e}$. Equation (3) gives the exact comparison
$$
 \ln\frac{W}{(32/27)^{h/3}}
 \le \frac{\ln2}{\lambda}\big(S-\theta h-F(q_j)+F(q_N)\big).
$$
The analytic target is one signed projection of $\sum \exp(\pi\mathrm i K\beta^i)$. A magnitude bound alone could lose cancellation. This replaces the longer [zeta-value test](zeta_band.md) for this sufficient condition.

## Finite evidence and limitations

[check_harmonic.py](check_harmonic.py) finds the following bounds through $10^6$. Every prefix of length 71 or larger passes $S+7<.539h$ in this range. Every suffix starting at $\lfloor N/2\rfloor$ passes the same test from $N=534$ through $10^6$. For $100000\le N\le10^6$ the latter mean is at most $.459077$. The script also checks all actual balances.

The calculation uses a 14-bit cylinder for each $q_i$ with midpoint obtained by setting the final tail to $1/2$. Round the midpoint to the nearest multiple of $1/4096$. Use $|f'|\le\pi\sqrt{41}/4<5.1$ to charge both errors. Taylor polynomials through degree 24, with rational argument $3.1415926536$ times the grid point, use an absolute remainder at most $\tfrac94(10^{-10}+3.1415926536^{25}/25!)$ including the change in $\pi$. After rounding to units of $10^{-8}$ the charge is 935757 such units per term. All subsequent comparisons are integer operations.

An independent [two-prime check](check_two_primes.py) counts steps for which $6d_i d_{i+1}$ is a nonresidue at 5 or 19. Such a step must have $w_i=1$ since otherwise the product is a square. Just these two primes certify every prefix through a million, with 341848 detected steps. The same test fails at length four for seed 21. This fixed pair was selected by a finite search, and no extrapolation is justified by it or by the [growing prime matrix theorem](path_rank.md).

The missing estimate is still pointwise at $K$. The all-horizon claim does not follow from a generic-phase metric theorem or from GRH alone in this argument.

## Extra slack specific to an actual integer start

For the orbit of 7 one can sharpen (3) on full prefixes by a term growing to infinity. Define $D_m=\#\{i<m:w_i\ne w_{i+2}\}$, $b=\log_2 3$, $C_*=(1+\log_2 11)/(b-1)$. Then for $N\ge3$,
$$
 S_{0,N}\ge N-\lambda E_N+F(q_0)-F(q_N)+\frac{D_{N-2}}{3000},
 \qquad
 D_m>\log_b(1+m/C_*)-1.
$$
In particular a full-prefix upper bound as large as $\theta N-7+(\log_b(1+(N-2)/C_*)-1)/3000$ would exclude a first failure.

Indeed the derivative bounds above give $G_0'''>1.5$ and $G_1''>1$. Thus $G_0(t)\ge t(t-.6)^2/4$ and $G_1(t)\ge(t-.4)^2/2$. If the slack at a step is below $.001$, then $t$ is within $.1$ of an equality node for that digit. For the zero digit this uses the minimum of $t(t-.6)^2$ on $[.1,.5]\cup[.7,1]$, which is $.005$. The only possible nearby ordered pairs $(q_i,q_{i+1})$ are consequently
$$
 (0,0),\quad (.4,.6),\quad (.6,.4)
$$
with errors less than $1/15$ in the first coordinate and $.1$ in the second. At consecutive low-slack steps the nodes must match since distinct nodes differ by at least $.2$. Three such steps imply $w_i=w_{i+2}$. Every disagreement therefore charges at least $.001$ somewhere in its triple and an index belongs to at most three triples.

To count disagreements write $H(x)=\lfloor3x/2\rfloor$. They compare the parities of $H^i(8)$ and $H^i(18)$ since $H^2(8)=18$. Their strictly positive gap is at most $11(3/2)^i$ by iteration. An agreement stretch of length $l$ starting at $i$ forces the gap divisible by $2^l$, since it is multiplied exactly by $3/2$ at each step. Starting at $i=0$, advance through each agreement stretch and the next disagreement. Each new index is at most $bi+1+\log_2 11$. After $D_m+1$ advances the index exceeds $m$, proving the stated bound. The stronger asymptotic gap estimate in [distance.md](distance.md) can also be substituted here, but is unnecessary for this elementary improvement.

## Uniform phase bounds

The [interval construction](harmonic_tree.md) shows that every neighborhood of $K$ contains a positive-dimensional set of phases with lower limiting mean at least $.55$, even with any prescribed finite prefix of the genuine avoidance condition followed by distance at least $.05$ from odd integers forever. Thus a uniform extension of the proposed estimate to such phases is false. The estimate at $K$ is unresolved.
