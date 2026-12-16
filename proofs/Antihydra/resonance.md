# How much of a prefix can consist of separated repetitions?

Research draft. The first result uses the published Subspace Theorem. The second uses [Theorem A of the reported effective abc proof](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L128-L137), which I have not independently audited. Neither result decides survival.

Let $x_0=8$, $x_{i+1}=\lfloor3x_i/2\rfloor$, $d_i=x_i-1$, $w_i=d_i\bmod2$, $a=2/3$, $b=\log_2 3$, $\alpha=b-1$. We have $2d_{i+1}=3d_i+w_i$ and $7(3/2)^i\le d_i<8(3/2)^i$. All logs below have base 2.

## Separated repetitive stretches

For fixed $k$ select up to $k$ disjoint intervals in the first $N$ bits of $w$. On each selected interval suppose the word is periodic of period $p_i$, allowing incomplete copies. Let $R$ be the total length selected and $L$ the least common multiple of the $3^{p_i}-2^{p_i}$, with empty lcm 1. Uniformly over those choices,
$$
 bR\le \alpha N+(3k+2)\log L+o_k(N). \tag{1}
$$
In particular, if every $p_i=o(N)$, then $R/N\le 1-\log_3 2+o(1)=0.369070\ldots+o(1)$. The intervening gaps are completely unrestricted. The estimate also holds with $R$ the sum of the $k$ longest constant runs, allowing both symbols. For constant runs $L=1$.

**Proof.** Write $G=N-R$ and use
$$
 7+\tfrac13\sum_{i<N}w_i a^i=a^N d_N.
$$
Keep the initial 7 as a coordinate. For each gap $[l,r)$ keep one coordinate $a^l D/3^{r-l}$, where $D=\sum_{l\le i<r}w_i 2^{i-l}3^{r-1-i}$. It satisfies $0\le D<3^{r-l}$. For each selected interval $[l,r)$ use two separate coordinates $a^l z_l,-a^r z_r$, where $z_i$ is the infinite discounted sum of its periodic extension from $i$ with weights $a^h/3$. These lie in $[0,1]$ before multiplication by the signed powers, and their denominators divide $L$ by geometric summation. Delete zero coordinates and iteratively delete any vanishing subsum. The initial 7 cannot disappear. All negative terms are right endpoints $-a^r z_r$ with distinct positive $r$ (omit empty intervals). Their total absolute value is at most $\sum_{r\ge1}a^r=2$. 

The remaining dimension $n$ is at most $3k+2$, and is at least two since $a^N d_N$ has 2-adic valuation at least $N$ whereas 7 is odd. At infinity and 3 use the coordinate forms, at 2 replace the first form by the sum of all coordinates. At these three places the first row of base-two log bounds is $(\log 7,-N,0)$ in the order infinity, 2, 3. A gap gives $(-\alpha l,-l,br)$ with sum $b(r-l)$. Each endpoint $i$ gives $(-\alpha i,-i,bi)$ with sum zero. The total is at most $\log 7-N+bG$. Outside those three places the product of the sup norms is at most $L$.

Suppose (1) fails with excess $\epsilon N$ along an unbounded sequence, $0<\epsilon<1$. Pass to fixed $n$. Divide the log bounds by $N$ and round each entry upwards on a grid of mesh $\epsilon/(12n)$. There are finitely many tables. For each, write $S$ for the sum and $c_{iv}$ for the entries minus their column means, divided by 8. The column sums are zero and the sum of column maxima is below 1 (the column ranges before division are at most $4,2,2$ and strictly smaller for large $N$). At $Q=2^{8N}$ the twisted height is bounded by
$$
 L 2^{NS/n}\le 2^{-\epsilon N/(2n)}
$$
for sufficiently large $N$. By [Evertse and Ferretti, Theorem 1.2 and (1.7)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4) with $\delta=\epsilon/(16n)$, outside a bounded range every such vector lies in the exceptional space defined by vanishing subsums. This contradicts deletion. The argument gives no effective last exceptional length.

## A simultaneous abc restriction before a terminal run

Let $j\ge1$ with $w_{j-1}=1$ and let $r=v_2(d_j)$. Then $w$ has exactly $r$ zeros from position $j$ before the next 1. These zeros consume one balance unit each. Write $\rho(u)=\prod_{p\mid u,\ p>3}p$. For every $0\le t<j$ put $h=j-t$ and
$$
 D_{t,j}=\sum_{i=t}^{j-1}w_i 2^{i-t}3^{j-1-i}.
$$
Define the following maximum over **all** suffixes ending just before the run,
$$
 M_j=\max_{t<j}\left\{\frac{d_t}{\rho(d_t)},\frac{3^{j-t}}{\rho(D_{t,j})}\right\}.
$$
For each rational $\eta>0$, assuming the reported effective abc result,
$$
 M_j\le 6\rho(d_j) (8\cdot3^j)^{\eta/(1+\eta)}
 \le 48\cdot2^{\alpha j-r}(8\cdot3^j)^{\eta/(1+\eta)} \tag{2}
$$
once $7(3/2)^j>K_\eta^2$, with $K_\eta$ the explicit tower in Theorem A. This threshold is far beyond practical computation.

**Proof.** The exact relation is $3^h d_t+D_{t,j}=2^h d_j$. The last digit guarantees $3\nmid D_{t,j}$, so the gcd $g$ of the three terms divides $d_t$ and $D_{t,j}$. Divide through by $g$ and denote the largest reduced term by $C$. We have $g\le D_{t,j}<3^h\le C$ and hence $C^2>2^h d_j$. Also $C\le8\cdot3^j$. The tower alternative is excluded. The radical of the reduced triple is at most
$$
 6\rho(d_j)\min\{\rho(d_t)D_{t,j}/g,\ (d_t/g)\rho(D_{t,j})\}.
$$
Use $C\ge 3^h d_t/g$, $D_{t,j}<3^h$ and $C^{1/(1+\eta)}\le\operatorname{rad}$ to obtain both bounds at once. Finally $\rho(d_j)\le d_j/2^r$.

For example, if an earlier zero run starts at $t$ and lasts $s$ steps, $M_j\ge 2^s$. The same bound detects powers of 3 and repeated large prime factors, even in the absence of another long zero run. At a sequence of near-maximal runs $r=\alpha j-o(j)$, all these earlier defects must have logarithm $o(j)$ simultaneously.

## How close this gets to the decision

A first failure during the run at $j$ requires $r\ge B_j+1$, where $B_j=3\sum_{i<j} w_i-j$. Thus any sufficiently late such failure satisfies
$$
 B_j+1+\log M_j\le \alpha j+\log 48+\frac{\eta}{1+\eta}(3+bj).
$$
For an otherwise fair initial segment $B_j=j/2+o(j)$ the room for $\log M_j$ is about $0.08496j$. No lower bound of that size on the defect is known here. Likewise (1) still allows an otherwise fair prefix followed by a run of scale $j/2$, since that run occupies only one third of the resulting prefix. These consequences narrow the possible mechanism of a crash but do not rule one out.


[The verification script](check_resonance.py) checks 6,633 cuts for 100 starting integers and 3,000 decompositions for seed 8. It tests the identities and radical upper bounds independently of abc. These finite tests do not verify either asymptotic theorem.
