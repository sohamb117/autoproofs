# One interval family for all positions of sparse errors

Assuming [Stephan, Proposition 3.1, pp. 4–5](https://arxiv.org/pdf/2611.16536#page=4) with the parameter dependence in its proof, I obtain, for every fixed positive integer $d$,
$$
 \liminf_{N\to\infty}\frac{E_N(d)}{\ln N\,\ln\ln N}
 \ge \frac{1}{\ln 4\,\ln(\log_2 3)}=1.5662375\ldots .
$$
Here $T(d)=\lceil 3d/2\rceil$ and $E_N$ counts odd inputs among the first $N$. The same bound holds separately for even inputs and for parity switches. The external preprint and its reported formalization have not been independently audited here. This improves the constant in [the previous argument](predictor.md) under that input. It gives no all-horizon survival claim.

## The interval input

Use $n$ independent forms over the rationals at each place with at most $R=n+1$ distinct forms overall, all nonzero maximal minors of the combined list equal to $\pm1$. At places outside $S=\{\infty,2,3\}$ use the coordinate basis with weights zero. At each place require weights summing to zero, each at most $1/3$ on $S$. Require semistability for every weight tuple. This means that for every subspace $U$, summing over places the minimum weight of a basis of restricted forms gives at most zero. The common auxiliary place can be 5.

For $\delta=c/n$ with fixed $0<c<1$, consider parameters $Q>1$ admitting a nonzero rational point $y$ for **some** such weights with
$$
 \prod_v\max_i |L_i^{(v)}(y)|_v Q^{-c_{iv}}\le Q^{-\delta}.
$$
Here the maximum includes the factor involving $c_{iv}$. On any sequence $Q=2^{6L}$ with positive integral $L$ increasing by factors at least $\rho>1$, the number of such indices is $O_{c,\rho}(4^n n^{O(1)})$ for fixed forms.

Indeed [Evertse–Ferretti (8.10)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=28) gives $m_2=4^n n^{O(1)}$, $C_2=2^{m_2^{2m_2}}$ since the joint height is 1. The initial range costs $O_\rho(1+\ln\ln C_2)$ indices. Above it use Stephan's **semistable** proposition. In [EF (14.1)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=49) the auxiliary tolerance has inverse $O(n^2 2^n/\delta)$, so the block count $m$ is $4^n n^{O(1)}$. The proposition uses at most $(n-1)(m-1)$ intervals whose endpoint power has logarithm $O_c(n+\ln n)$, so each costs only polynomially many indices. This step requires the common family across weights.

## A grouping lemma for a zero sum

Let $z_1,\ldots,z_M$ be rationals integral outside $S$, with total zero and no proper nonempty zero subsum. For each $v\in S$ take exponents $e_{iv}$ such that for every proper nonempty group $B$
$$
 |\sum_{i\in B}z_i|_v\le 2^{L e_{Bv}},\qquad e_{Bv}=\max_{i\in B}e_{iv}.
$$
For a collection $D$ of groups put
$$
 W(D)=\sum_{v\in S}\left(\sum_{B\in D} e_{Bv}-\max_{B\in D}e_{Bv}\right).
$$
Suppose the singleton partition has $W\le-\eta<0$ and the range in each column is at most 2. Among all partitions with at least two groups choose $P$ minimizing $q=W(P)/(|P|-1)$. Write $n=|P|-1$. Then $q\le-\eta/(M-1)$. Two groups would give opposite nonzero numbers, contradicting the product formula since $W(P)<0$. Hence $n\ge2$.

For every nonempty $D\subseteq P$,
$$
 W(D)\le (|D|-1)q. \tag{1}
$$
For proper $D$ merge its members. The numerator decreases by $W(D)$ and the denominator by $|D|-1$, proving (1) by minimality. For $D=P$ it is equality.

Work in the hyperplane $\sum_{B\in P}Y_B=0$ using the first $n$ coordinates as variables. At each place of $S$ omit a coordinate of maximal exponent, using the other $n$ as forms. Outside $S$ omit the last. All nonzero maximal minors are units. In each selected column subtract its mean and divide by 6 for the weights. The range condition gives the common bound $1/3$. For $Q=2^{6L}$ the point of group sums has twisted height at most $2^{Lq}$, by multiplying the bounds from the column means.

**Semistability.** For a subspace $U$ of dimension $h$ in the hyperplane take a matrix with kernel $U$ and $n+1-h$ independent rows including the all-ones row. All columns are nonzero. Order a column basis and group the columns according to the first initial span containing them. This partitions $P$ into $n+1-h$ nonempty layers $D_j$. Any choice of one column per layer is a basis, by triangularity. Its complement gives independent coordinate forms on $U$, since a kernel vector supported on the chosen basis must vanish.

At each place choose a maximum exponent in each layer, breaking ties to include the designated omitted coordinate. The complement therefore uses only available forms. Its total raw weight summed over places is $\sum_j W(D_j)\le hq$ by (1). Centering subtracts $hq$ and scaling preserves the sign. This proves semistability even over the algebraic closure. Only the dimension and three omitted indices matter for the forms, giving at most $(n+1)^3$ systems per dimension.

## Application to the orbit

Put $H(x)=\lfloor3x/2\rfloor$, $a=2/3$, $b=\log_2 3$, $\alpha=b-1$. Fix $0<A<1$. On any sequence of lengths as above, at most $O_{A,\rho}(4^K(K+1)^{O(1)})$ lengths admit integers $u>v\ge0$ with
$$
 3(u-v)\le 2^{AL},\qquad \#\{j<L:H^j(u)\not\equiv H^j(v)\pmod2\}\le K.
$$
Indeed put $z_0=3(u-v)$ and for each disagreement time $s$ use $z_s'=\pm a^s$ with sign given by the parity of the lower orbit minus that of the upper. Complete the list by
$$
 -F=-3a^L(H^L(u)-H^L(v)).
$$
This sums to zero by telescoping. Without the endpoints the earliest time has uniquely least 2-adic valuation. With the first endpoint only, its size dominates since $\sum_{s<L}a^s<3$. Complements settle all remaining cases. There must be at least one disagreement by divisibility at 2.

Use the following exponents, adding $\log_2(2M)/L$ throughout the real column to allow for group sums and $|F|\le 2\cdot2^{AL}$. Here $w=s/L$.

| Term | Real | 2 | 3 |
|---|---:|---:|---:|
| First | $A$ | 0 | 0 |
| Error | $-\alpha w$ | $-w$ | $bw$ |
| Last | $A$ | $-1$ | $b$ |

Omit the last, first, last respectively for the singleton calculation. Each error contributes zero since $b=1+\alpha$. Thus $W\le A-1+(K+1)\log_2(2K+4)/L$. For $L\ge 2(K+1)\log_2(2K+4)/(1-A)$ apply the lemma with $\eta=(1-A)/2$. Smaller lengths cost $O_A(1+\ln(K+1))$ indices. In the interval input take $\delta=(1-A)/(12(K+1))$ **at all dimensions**. The same calculation gives $4^n(K+1)^{O(1)}$ since $\delta^{-1}=O_A(K+1)$, $2\le n\le K+1$. Sum over the systems and dimensions. No count of the positions or partitions is needed.

Now use fixed $x>y\ge0$ and successive disjoint blocks starting at $t_j$, of length $L_j=\lceil\lambda t_j\rceil$, with $t_0=1$ and $\lambda>\alpha$. The lengths eventually grow by a fixed factor greater than one. Take $u=H^{t_j}(x)$, $v=H^{t_j}(y)$. Strict increase preserves ordering and $u\le x2^{\alpha t_j}$, so any $\alpha/\lambda<A<1$ works eventually. There are $J\sim\ln N/\ln(1+\lambda)$ complete blocks. For fixed $0<\epsilon<1$ set $K=\lfloor(1-\epsilon)\ln J/\ln4\rfloor$. Only $o(J)$ blocks have at most $K$ disagreements. Sum and send $\epsilon\downarrow0$, $\lambda\downarrow\alpha$.

Take $x=d+1$, so $H^i(x)=T^i(d)+1$. Comparing with $y=1$ counts odd shifted inputs, and $y=0$ counts even ones. Comparing $H(x)$ with $x$ counts switches (use $N-1$ positions). This works for each fixed seed. The permissible starting block depends on the seed, and $\ln N\ln\ln N=o(N)$.

## Uniform multiplier range

For fixed $0\le\beta<1$, uniformly for odd $1\le a'\le 2^{N^\beta}$, the same liminf for $E_N(7a')$ holds with the constant multiplied by $1-\beta$. More generally the pair can vary with $N$ as long as $x-y\le 7\cdot 2^{N^\beta}$. Indeed
$$
 H^t(x)-H^t(y)+1\le (3/2)^t(x-y+1)
$$
by the one-step bound. Use just the blocks starting after $N^{\beta+\xi}$ for fixed $0<\xi<1-\beta$. Their count is asymptotic to $(1-\beta-\xi)\ln N/\ln(1+\lambda)$, and the size condition is uniform. The sparse-length count already allows different pairs at every length. Let $\xi$ decrease to zero. The adversarial congruence $21a'\equiv-1\pmod{2^N}$ requires $a'\ge(2^N-1)/21$, outside this range for large $N$.

## Periodic predictions

On each of the original blocks one can instead predict the parity word of $H^i(8)$ by an arbitrary binary word of period $p=o(L/\ln\ln L)$, with the little-oh bound uniform over the choices. The same lower bound holds for total errors for a fixed $\lambda$ with denominator $\ln4\,\ln(1+\lambda)$. To see this use [equation (1) here](predictor.md) with denominator $D=3^p-2^p$. The first term is $3D(x_t-z_0)$, the error terms are $\pm Da^s$, and the last term is $-3a^L D(x_{t+L}-z_L)$. Their subsums obey the same argument since $x_t\ge8$ and $0\le z_0\le1$. Take $A$ as before for $3x_t$ and add $bp/L$ throughout the real column. The extra cost is at most $(K+1)bp/L$. Discard the first $\lceil\sqrt J\rceil$ blocks so that $\ln\ln L\gg\ln J$, making this cost uniformly $o(1)$. All column ranges are unchanged. For different $p$ and words the forms still belong to the very same families.
