# Which moments can bound the prime-pair mass at −6?

Research proof for review. This strengthens the obstruction in [the terminal sum calculation](endpoint_mass.md). The first result is at the actual target 8. The other two distinguish second and third powers on almost every target. The remaining pointwise third-power estimate is open.

## Results

Write $N=3k+1$, $Q=2^N$, $J=2k+1$, $H(x)=\lfloor3x/2\rfloor$. Let $e(x)$ count even terms in the first $N$ inputs starting at $x$. Take the terminal masses $F_0(z)$ (residues) and $F(z)$ (normalized primes) from [the previous note](endpoint_mass.md), using the **inequality** cutoff $e(p)+e(q)\ge J$ and the initial sum $p+q\equiv2-x\pmod Q$. Put $U_t=\sum_z F_0(z)^t$ and $V_t=\sum_z F(z)^t$. The prime conclusions assume the [reported Dirichlet GRH](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L140-L196), without an independent audit. The residue statements are unconditional.

1. For the fixed sum $-6$, i.e. $x=8$, at every $N\ge10^6$ in this progression,
$$
 U_1>2^{N/12-61},\qquad V_1>2^{N/12-62}.
$$
Even grouping the terminal sums into $2^{N/12-62}$ or fewer classes will always leave a class of prime mass greater than one. This is independent of whether seven survives.
2. Uniformly within any fixed class of even targets modulo $2^L$, $1\le L\le .001N$, all but an exponentially small fraction of residues modulo $Q$ satisfy, for sufficiently large $N$,
$$
 U_2>2^{.002N},\qquad U_3<2^{-.04N}.
$$
On the same set $V_2>2^{.001N}$ and $V_3<10^{-6}$. This allows the low bits of the target 8 to be fixed through $L$. The exceptional set can still contain 8.
3. At seven itself, $V_3<1/2$ at each remaining candidate length would suffice for survival. A deficit gives one prime mass above $.999$ by [the prime transfer](endpoint_mass.md). Among positive integer powers, three is the first with a small sum on typical targets. This does not establish its upper bound for the fixed target.

## One tree for all the moments

Start at $y=-x$. Take $c_0=0$. At subsequent times admit every $c\in\{0,1,2\}$ such that
$$
 y'=(3y+c)/2
$$
is integral. Put $B=0$ initially, then add $3c-2$ at a step. An accepted path has $B\ge0$ at the end, with no intermediate constraint. This is exactly the cutoff $\sum c_i\ge J$.

By the binary and ternary inversions in [the terminal sum calculation](endpoint_mass.md), each accepted path with $j$ digits equal to 2 makes a distinct cell of mass $4^{-j}$. Indeed its weighted digit sum is $3^Nx$ modulo $2^N$, and reducing the same digit sum modulo $3^N$ recovers all trits in reverse order. Therefore $U_t$ is the total accepted weight with local factors $1,1,4^{-t}$ on $0,1,2$ respectively. In particular no prime assumption enters the tree analysis.

## A uniform lower bound from every even state

Set $a=53/50$ and $P(b)=\min(100,\max(0,b))^2$. Let $Z(n,y,b)$ be the weight accepted after $n$ more steps starting at state $y$ and balance $b$, at power one, with all steps now unrestricted apart from integrality. For every even integer $y$ and every integer $b$,
$$
 Z(n,y,b)\ge 2^{-60}a^n P(b). \tag{1}
$$

For $n\le21$ and positive $b$, always choose 2 at even inputs and 1 at odd inputs, giving at least $4^{-21}$ since the balance never falls. This suffices by the rational check $4^{21}a^{21}10000<2^{60}$. Nonpositive $b$ is immediate. We give the induction for $1\le b\le100$, with larger balances covered by monotonicity.

At even $y$ exactly one child is even. Write $c$ for the digit leading to that child and $2-c$ for the digit leading to the odd child $v$. There are $r=v_2(v+1)$ consecutive odd inputs on the second branch before it becomes even, taking $r=\infty$ at $v=-1$. This follows from $y'+1=3(y+1)/2$ at odd inputs. In particular **the even child is congruent to $c-2$ modulo $2^r$**. For $c=0$ it is $v-1$, and for $c=2$ it is $v+1$.

Here is the finite calculation used to exploit that congruence. Set $G_0(y,b)=0$. For $l\ge1$ put
$$
 G_l(y,b)=
 \begin{cases}
 a^{-1}G_{l-1}((3y+1)/2,b+1)&y\text{ odd},\\
 \max\{P(b),\,a^{-1}[G_{l-1}(3y/2,b-2)+G_{l-1}(3y/2+1,b+4)/4]\}&y\text{ even}.
 \end{cases}
$$
This is a discounted sum of $P$ at stopping nodes where the state is even, at depths strictly below $l$. The maximum allows stopping immediately at an even input. A node still running at depth $l$ is discarded. It depends only on $y\bmod 2^l$. We may use (1) at each retained node after the first step by induction, since the remaining horizon is then smaller.

Use $D_0=8,D_2=20$, $l=\min(r,D_c)$, and $w_0=1,w_2=1/4$. The following finite inequalities suffice:
$$
 \frac{w_c}a G_l(c-2,b+3c-2)
 +\mathbf1_{l<D_c}\frac{w_{2-c}}{a^{1+l}}P(b+3(2-c)-2+l)
 \ge P(b). \tag{2}
$$
The second term follows the odd branch to the next even input when $r<D_c$. For a longer run we discard that branch entirely. This prevents arbitrarily long waits from invalidating the induction. Every retained node is at depth at most 20. The [exact checker](check_pressure.py) scales $G_l$ by $212^l$ and verifies all 2,800 inequalities with integers and fractions. The minimum ratios of left to right exceed 1.101 and 1.011 for the two cases. Multiplying (2) by $2^{-60}a^n$ proves (1).

For $x=8$, the prefix $0,2,1,1,1,1$ takes the state from $-8$ through $-12,-17,-25,-37,-55$ to $-82$, with balance 6 and weight $1/4$. Thus $U_1\ge9\cdot2^{-60}a^{N-6}>2^{N/12-61}$ since $a^{12}>2$.

## A lower bound for the second moment on almost all targets

Prescribe the first $L$ digits by taking the binary path of $-x$ through that prefix. It has no 2s, satisfies $c_0=0$, and contributes weight one. Over uniform targets in the given class, the state after $L$ is uniform modulo $2^{N-L}$ because it changes by $-3^L$ with each increment of $2^L$ in $x$.

Use successive blocks of 13 steps. For an input residue $y\bmod 2^{13}$ let
$$
 Z_y=\sum_{\pi}16^{-j(\pi)}u^{s(\pi)},\qquad u=157/100,
$$
where $s$ is the digit sum, $j$ counts 2s, and the paths $\pi$ are all integral paths of length 13 without a cutoff. Sample a path with probability its summand divided by $Z_y$. Its log weight at power two minus its log sampling probability is
$$
 L_\pi=\log_2 Z_y-s(\pi)\log_2 u .
$$
The pairs $(s,L_\pi)$ from successive blocks are independent and identically distributed when averaged over targets and sampling. Indeed the chosen path uses only 13 low bits and fresh randomness. Conditional on them, the remaining high part passes to the next state with odd coefficient $3^{13}$.

The [rational check](check_pressure.py) evaluates $Z_y$ and its corresponding first moment of $s$ by recursion, and encloses logarithms by the series for $2\operatorname{atanh}$. Under uniform input and the displayed sampling law,
$$
 \mathbb E s/13>.668,qquad \mathbb E L_\pi/13>.003 .
$$
By the exponential tail bound for sums of bounded independent variables, except with exponentially small probability the two sample averages per step exceed $.6678$ and $.0025$ respectively. There are at least $.999N-12$ sampled steps. Thus the digit sum exceeds $J$ eventually even ignoring the initial prefix and final incomplete block. Fill that last block with digits 0 and 1 following parity, at no cost. By Markov applied to the conditional failure probability, all but an exponentially small fraction of targets have sampling success probability at least $1/2$. On each such target summing the ratio of true weight to sampling probability gives
$$
 U_2\ge\tfrac12 2^{.0025(.999N-12)}>2^{.002N}
$$
eventually. This lower bound concerns the inequality cutoff.

## An upper bound for the third moment on almost all targets

Use $v=9/5$. A path with digit sum at least $J$ contributes at most its weight multiplied by $v^{s-J}$. On the prescribed prefix each state has tilted row sum at most $\max(v,1+v^2/64)=v$. For each prefix path the high bits are uniform. Thus the remaining $N-L$ steps contribute on average $((1+v+v^2/64)/2)^{N-L}$, by revealing one bit at a time. With the same rational check,
$$
 \mathbb E U_3\le v^{L/3}\left(\frac{1+v+v^2/64}{2v^{2/3}}\right)^{N-L}
 <v^{L/3}(.964)^{N-L}<2^{-.05N}.
$$
Markov gives the assertion with at most $2^{-.01N}$ exceptional fraction. Neither the counting measure nor the prefix conditioning selects the one continuation of 8.

## Transfer to primes

With $\epsilon=1000/N^2$ the earlier prime comparison gives $\|F-F_0\|_t\le2\epsilon+\epsilon^2$ for all $t\ge2$. Apply the triangle inequality to obtain the claims for $V_2,V_3$. For $t=1$ use the cellwise error from that proof and Cauchy over cells. The number of first coordinates in a cell of total digit sum $C$ is $2^C F_0(z)$. Since $C\ge J$ and the classes in distinct cells are disjoint,
$$
 |V_1-U_1|\le2\epsilon\sqrt{U_1}+\epsilon^2 .
$$
This proves the prime lower bound at the actual target. It improves the earlier first-moment obstruction, which exhibited other multipliers and made no claim of exponential growth at seven.
