# How close to seed 8 can the collision argument go?

This note extends the [two-window argument](horizon.md) in a different direction. Here the origin of time is moved **past an arbitrary prescribed prefix**. The resulting window is shorter, but the prescribed length need not be small relative to the whole experiment. It also identifies a precise obstruction to inferring the fate of 8 from this estimate.

Use $H(x)=\lfloor3x/2\rfloor$. Score each even input $+2$ and each odd input $-1$. Fix $L\ge0$, $d>0$ and $x_0\in[1,2^L]$. Test the $2^d$ seeds
$$
 x=x_0+2^L z,\qquad 0\le z<2^d.
$$
Write $m=L+d$. These seeds share the first $L$ parities and then realize each $d$-bit word exactly once. The latter follows since $H^L(x)=H^L(x_0)+3^Lz$ and the parity map on $d$ bits is bijective. A **local deficit** is a negative total score counted from time $L$, ignoring all earlier contributions. A first failure after a surviving prefix requires a local deficit.

## Results

For a uniform choice of $z$, the following bounds hold.

1. Uniformly in all $L,x_0$, the probability of any local deficit at a length between $d$ and $\lfloor1.56d\rfloor$ is at most $2^{-10^{-6}d}$ for sufficiently large $d$. This part is elementary.
2. With [effective abc, Theorem A](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L128-L137), one can replace 1.56 by **1.95** and the exponent $10^{-6}$ by $10^{-7}$ when $m$ is sufficiently large and $d\ge m/\sqrt{\log_2^{(5)}m}$. Here the superscript means five iterated logarithms. This condition permits $d=o(m)$, with an impractically large threshold. No audit of the reported abc proof is assumed.
3. A separate finite lattice test on three integers certifies specific cases without those asymptotic thresholds. At $L=2^{38}$, $d=16384$, the fraction with a local deficit at any length $16384$ through $28672$ is less than $2^{-46}$, simultaneously for every $x_0$. This is a statement about the next block by itself. It certifies no additional steps on the individual trajectory of 8. See [the reported checkpoint](https://wiki.bbchallenge.org/wiki/Antihydra).

## From a lattice to a probability

Fix $r$ additional steps, and choose $1\le\ell\le d$. Group the seeds by their first $m-\ell$ parities. Within one group they are in one class modulo $2^{m-\ell}$. To look for equal $r$-bit parity words starting at $m$, take two such seeds. Their difference is $2^{m-\ell}v$ with $0<|v|<2^\ell$. The difference at time $m-\ell$ is $3^{m-\ell}v$. On the following $\ell$ bits use
$$
 D_\ell(e)=\sum_{i<\ell}2^i3^{\ell-1-i}e_i
$$
with $e_i$ equal to 1 for an odd input. Subtracting the two affine recurrences, the equality of future words forces
$$
 u\equiv 3^m v\pmod{2^{r+\ell}},\qquad |u|<3^\ell,\quad |v|<2^\ell, \tag{1}
$$
where $u$ is the difference of the two $D_\ell$ values. If the rectangle (1) contains only the origin, the maximum probability of any specified future word is $2^{-\ell}$. More precisely, it is at most that amount since each of the $2^{d-\ell}$ groups contributes at most once. If each group instead contributes at most $K$, replace this by $K2^{-\ell}$.

Let the free $d$-bit word have at least $p d$ evens, with $p<1/2$. The proportion discarded is at most $2^{-d(1-h_2(p))}$, where $h_2$ is binary entropy. A deficit $s$ steps later forces fewer than $(d+s)/3-pd$ evens in those $s$ steps. For any $0<z_*<1$ such that $(1+z_*)^3\ge8z_*$, the number of possible $r$-words with a deficit somewhere is at most
$$
 \sum_{s=1}^r 2^{r-s}(1+z_*)^s z_*^{-((d+s)/3-pd)}
 \le r(1+z_*)^r z_*^{-((d+r)/3-pd)}. \tag{2}
$$
This follows from the binomial theorem, and the summand is nondecreasing. For $r=\lfloor cd\rfloor$ put $w=(1+c-3p)/(3c)$ and use $z_*=w/(1-w)$. The exponent on the right is $r h_2(w)+O(\log d)$. The loss for the union over all $s$ is already included.

## Proof of the uniform version

Use $c=0.56$, $p=0.499$, $b=\log_2 3$, $\theta=1-1/b$, $\ell=\lfloor r/b\rfloor-4$. The following adapts the determinant argument of [Yi Yu, §4](https://zenodo.org/records/24803825/files/ext_other_beavermatholympiad_beaver_math_olympiad_pro_ca77d6.pdf?download=1), but uses both ends of the word at once.

For a fixed group and fixed future word, the points with coordinates $D_\ell$ and the integer quotient of the seed displacement by $2^{m-\ell}$ are collinear. Their difference determinants are multiples of $2^{r+\ell}$, yet have magnitude below $2\cdot3^\ell 2^\ell<2^{r+\ell}$. If there are two distinct points, let $(U,V)$ be a primitive direction with $U>0$. Both coordinates are odd, since the differences have equal 2-adic valuation by (1). In particular the $D_\ell$ are congruent modulo $U$ and lie in an interval of length at most $2^\ell U$.

Put $B=\log_2 U$, $t=\lfloor B/b\rfloor$, and
$$
 j=\max(0,\lfloor\ell-B/(b-1)\rfloor-12).
$$
The initial $j$ and final $t$ positions are disjoint. Leave free the even-numbered positions (zero-based) in the initial $j$ and all of the final $t$, fixing all other bits. The final $t$ bits contribute in an interval of length at most $2^{\ell-t}3^t\le 2^\ell U$. Two different initial choices have distance at least one fifth of their first differing weight because later free weights there decrease with ratio $4/9$. When $j>0$ this distance is at least $3^{\ell-1}(2/3)^j/5>2\cdot2^\ell U$. Thus at most one initial choice is possible, allowing for both the target interval and the variation of the final bits. Once the initial choice is made, the trailing bits contribute $2^{\ell-t}D_t$, distinct modulo the odd $U$ because $3^t\le U$ and the $D_t$ are distinct. Hence
$$
 K\le2^{\ell-t-\lceil j/2\rceil},\qquad
 t+\lceil j/2\rceil\ge\theta\ell-O(1).
$$
The latter follows by minimizing $B/b+\max(0,\ell-B/(b-1))/2$ at $B=(b-1)\ell$. A future word therefore has probability at most $2^{-r\theta/b+O(1)}$. In (2), $w=0.0375$, $h_2(w)<0.231$ and $\theta/b>0.2328$. Also $1-h_2(0.499)>2.8\cdot10^{-6}$. This proves the first bound, independently of $L$.

## Proof with effective abc

Use $c=0.95$, $p=0.49975$, $\ell=\lfloor0.6304r\rfloor$. Then $w=0.15815789\ldots$, $h_2(w)<0.6299$, and $1-h_2(p)>1.8\cdot10^{-7}$. It suffices to exclude nonzero points in (1).

As in the [collision proof](horizon.md), write $3^m v-u=2^{r+\ell}w'$ and reduce by the gcd. The largest term $C$ of the resulting positive triple satisfies $3^{m-\ell}\le C\le2^{3m}$ for large $m$, and its radical $R$ satisfies
$$
 R/C\le12\cdot 2^{b\ell-r}\le 12\cdot2^{-0.00079 d+O(1)}.
$$
Indeed $0.95(1-0.6304 b)>0.00079$. The nonzero rectangle points have both coordinates nonzero and $w'\ne0$ by size. Take $\epsilon=d/(10000m)$. The inequality $C\le R^{1+\epsilon}$ is impossible for large $d$, since the $\epsilon$-loss costs at most $0.0003d$ bits.

For the reported threshold $\operatorname{tow}_6(10^{15}(1+\lceil1/\epsilon\rceil))$, write $s=\log_2^{(5)}m$. Its top argument is $O(10^{19}\sqrt{s})=o(s)$ when $d\ge m/\sqrt{s}$. The threshold is then below $C$, by taking six logs and using $\log_2 C\ge b(m-\ell)\gg m$. This use of a varying $\epsilon$ needs quantitative dependence. Qualitative finiteness at each fixed $\epsilon$ would not justify that step.

## Exact finite certificate

Run `python3 local_certificate.py`. The Euclidean algorithm constructs a basis $(x,s),(y,t)$ of (1)'s lattice, with $x\ge3^\ell>y\ge0$ and $st\le0$. If $|t|\ge2^\ell$ no nonzero point fits. Indeed coefficients of like sign with a nonzero first coefficient give first coordinate of magnitude at least $x$. Opposite signs with nonzero second coefficient give second coordinate of magnitude at least $|t|$, and the single basis-vector cases follow directly. The code verifies the determinant and both congruences.

For $d=16384$, $r=12288$, $\ell=7680$, $L=2^{38}$, the bit-length margin on $|t|$ is 114. It uses an exact binomial sum for fewer than $\lceil0.47d\rceil$ evens and rational (2) with $z_*=9/50$, rounding the exponent up. The resulting fraction is below $2^{-46}$. The test needs only modular exponentiation and integer arithmetic. It does not enumerate or certify the trajectory of 8.

The [counterexample construction](endpoint.md) explains why the certificate cannot select the smallest seed in a class.
