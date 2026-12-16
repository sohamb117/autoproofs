# Exact displacement of the avoidance boundaries

An elementary identity for rational dilation. The [nearby-phase construction](harmonic_tree.md) disproves one uniform relaxation of the exclusion zones. Here the boundaries can be moved in both directions with explicit amounts determined by their dyadic valuations. This preserves the length and translates the entire survivor interval when both displacements agree and both ends have moved.

## A test specified without the orbit

Set $a=2/3$, $\beta=1/a$, $n\ge1$. For $s\ge1$ and nonzero integer $m$ put
$$
 L_s(m)=a^{\min(1+v_2(m),s)}.
$$
Pick signed constants $l,r$ independently in $[-1/6,1/6]$. At time $i<n$ with $s=n-i$ replace the ordinary closed sectors by
$$
 A_s(l,r)=\bigcup_{k\in\mathbb Z}
 [2k-a+lL_s(3k-1),\ 2k+a+rL_s(3k+1)].
$$
The left endpoint of each sector is $a(3k-1)$ before displacement and the right is $a(3k+1)$. The multipliers $3k\pm1$ do not vanish. Let $Y$ consist of $y\in[d,d+1]$ satisfying $\beta^i y\in A_{n-i}(l,r)$ for all $0\le i<n$.

**Result.** Write $d_0=d>0$ integral, $d_{i+1}=\lceil3d_i/2\rceil$. For $d=7$ and $n\ge4$,
$$
 \boxed{Y=a^n[d_n+l,d_n+1+r].} \tag{1}
$$
This also holds for general $d$ once both parities occur. Before then, if the lower endpoint has never moved keep it at $d$, and if the upper endpoint has never moved keep it at $d+1$. The two exceptions correspond to a word of all zeroes or all ones, respectively.

For example set $l=-1/6,r=1/6$. A point may now trespass into an original forbidden sector. Nevertheless it lies within $(7/6)a^n$ of the exact phase $K$ at seed seven. The mean of the harmonic from [the one-frequency test](harmonic.md) over $n$ steps changes by at most $11.9/n$ from its value at $K$, by $|f'|<5.1$ and geometric summation. The same bound on the **sum** of errors, 11.9, applies on any suffix. So a uniform upper bound of $\theta h-19$ for a common suffix of length $h$ on this enlarged set would suffice. Conversely a bound of $\theta h-31$ at $K$ alone implies that enlarged-set estimate. There is no proof here of either bound.

## Why the valuation is the right delay

The exact boundary $am$ reaches the odd integer $3^{v_2(m)}m/2^{v_2(m)}$ precisely $1+v_2(m)$ steps later. Earlier positive times correspond to even integers. A displacement at this boundary is multiplied by $\beta$ at each step until the odd integer is reached or the horizon ends. This gives the rule $L_s(m)$.

For a direct proof, work in the coordinate $z=\beta^iy$ after the first $i$ tests. The surviving interval has endpoints $d_i$ and $d_i+1$ displaced, respectively, by
$$
 l a^{\min(v_2(d_i),n-i)},\qquad r a^{\min(v_2(d_i+1),n-i)}
$$
if that endpoint has moved, and zero otherwise. This holds at $i=0$. Both displacement magnitudes are at most $1/6$. If $d_i$ is even the left endpoint stays and a new cut replaces the right at $d_i+a+rL_s(3d_i/2+1)$. If $d_i$ is odd the right endpoint stays and the new left cut is $d_i+1-a+lL_s((3d_i+1)/2)$. To see there is exactly one cut, the old odd endpoint is within $1/6$ of an odd integer whereas the two neighboring displaced edges are at least $1/3-1/9>1/6$ away. The old even endpoint remains strictly inside its sector. Thus the earlier feasible set cannot split.

Under dilation the inherited even endpoint loses one factor of two, so its displacement is exactly the one claimed at $i+1$. The new endpoint is $m$ with displacement $l$ or $r$ times $\beta L_s(m)=a^{\min(v_2(m),s-1)}$. This proves the induction. At $i=n$ return to the initial coordinate. For seven the first four bits are 1110, so both endpoint types have moved.

## Aggregate precision

For the one relevant cut at step $i$, $m_i=\lfloor3d_i/2\rfloor+1$. Its valuation is exactly the number of consecutive opposite bits immediately following $w_i=d_i\bmod2$. Indeed the newly created endpoint is multiplied by $3/2$ at every following opposite bit until it becomes odd. Counting the initial cut as one, the total exponent used for all the relevant displacements equals
$$
 \sum_{i<n}\min(1+v_2(m_i),n-i)=2n-r_0,
$$
where $r_0$ is the length of the initial constant run, truncated at $n$. Each later run is counted precisely once in addition to the $n$ base contributions. In particular for seven this total is exactly $2n-3$ for $n\ge4$. This is a statement about the exponents at active cuts and does not bound the computational cost of finding them.

At seed seven, even a uniform enlargement by
$$
 \epsilon_n=\frac16 a^{\lceil(1-\log_3 2)n+3\rceil}
$$
at every boundary keeps the phase within $(7/6)a^n$ of $K$. On $y\in[7,8]$ every potentially relevant boundary at time $i$ has $|m|\le 9\beta^{i+1}$ (since $am$ is within $1$ of the phase). Thus $1+v_2(m)\le 1+\log_2 9+(i+1)\log_2\beta$. Intersect this affine upper bound with $n-i$ to get at most $(1-\log_3 2)n+(\log_2 9+\log_2 3)/\log_2 3= (1-\log_3 2)n+3$. The uniform enlargement is contained in the variable one on the relevant range.

## A smooth version and what remains

For seven and $n\ge4$, take $l=r=u$ and average the product of the $n$ sector indicators over $u$ with any smooth probability density supported in $(-1/6,1/6)$. By (1) this equals the convolution of the original interval indicator with the density rescaled to $a^n$. The **same** displacement variable must be used at every level. The result is smooth, has integral $a^n$ and keeps the location error just proved. This rule has no need to precompute the orbit. Determining the direction of the moving cuts remains the Antihydra problem.

[check_exit_guard.py](check_exit_guard.py) enumerates full interval unions with rational endpoints for five displacement pairs and every positive representative $1\le d\le 2^n$ through $n=10$. These 2,046 seed-length pairs include the constant-word boundary cases. It checks the precision bound and additional windows at seed seven through length 500. [The beta-law reduction](exit_law.md) gives a complementary approach using the exact sectors with a vanishing weight at their edges.
