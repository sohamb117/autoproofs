# Removing the certified forbidden-phase peak

The [counterexample](peak.md) rules out the old global estimate. The following repair is an open sufficient condition only. Use the notation $a,\beta,\nu,c,\xi_N$ of [the original deduction](symmetric.md). Define
$$
 P(x)=\max(1-3\|x\|,0),\quad
 J(x)=(31 P(x)+e^{-x^2})/32,\quad
 U(x)=\widehat\nu(x)\prod_{j\ge0}J(a^j x).
$$
The triangular function is the normalized circular autocorrelation of an interval of length $1/3$, so its Fourier coefficients give a probability on the integers. The Gaussian is also a characteristic function. The infinite product converges locally uniformly because $1-J(x)=O(|x|)$ at zero. Thus $U$ remains a probability transform. At the certified integer peak $k$, the $j=9$ argument has distance exactly $1/3$ (verify the remainder of $2^9k$ modulo $3^9$). Hence $U(k)\le\exp(-(a^9 k)^2)$. The previous witness no longer works.

A sufficient condition is now
$$
 \int_{\mathbb R}(1+x^2)^{524} U(x)^2\,dx\le e^{200000}. \tag{1}
$$

## Why this would suffice

Suppose first failure occurs at $N>10^6$. On the interval $x=(d_N+u)/2$ with $1/4\le u\le3/4$, the log of $\widehat\nu$ differs from its value at $\xi_N$ by less than 20000. Define $q_N=u$ and $q_i=(w_i+2q_{i+1})/3$ backwards. Then $a^{N-1-i}x=(d_i+q_i)/2$, so $P$ at that argument is $q_{i+1}$ if $w_i=1$, $1-q_{i+1}$ otherwise. If $r_i$ counts consecutive bits opposite to $w_i$ immediately after $i$ up to the end, this gives $P\ge a^{r_i}/3$ unless the opposite stretch reaches the end, when $P\ge a^{r_i}/4$. One may simply use $a^{r_i}/4$ in all cases, but a sharper bound follows by observing that each run after the first is counted just once, and only the final bit and the bit before the last run can require denominator 4. Therefore $\sum r_i\le N$ and
$$
 \prod_{j<N}J(a^j x)\ge (31/32)^N(3/4)^2(a/3)^N.
$$
At $j=N$ the argument is below 3. For the first ten remaining factors bound $J(z)\ge e^{-z^2}/32$, then use $J(z)\ge1-3z$ for $0\le z\le3a^{10}$ and $\ln(1-3z)\ge-6z$. This costs less than 100 in negative log. By [the first-failure product bound](symmetric.md),
$$
 \ln U(x)>-124000-20000-36c-101-
 N(32c+\ln(9/2)+\ln(32/31)).
$$
Since $x>\beta^N$ and $524\ln\beta-32c-\ln(9/2)-\ln(32/31)>0.376$, integrating over this interval of length $1/4$ contradicts (1).

## Which frequencies remain?

On $[\beta^n,\beta^{n+1}]$ a single argument $a^j x\ge16\sqrt{n+1}$ at distance at least $1/3$ from the integers bounds $U(x)$ by $e^{-256(n+1)}$. Even after squaring and weighting, the total contribution from all such frequencies over both signs with $n\ge0$ is below $2^{526}$, by bounding $1+x^2\le2\beta^{2(n+1)}$ and summing the geometric series since $1049\ln\beta<426$.

For all other frequencies take $r=\lceil\log_\beta(16\sqrt{n+1})\rceil\le n$. Reading from $a^{n-r}x$ up to $x$ all phases are in the outer thirds. The integer parts of twice these phases must follow $T(d)=\lceil3d/2\rceil$ starting at an integer $d\le72\sqrt{n+1}$. Thus only $O(\sqrt n)$ intervals of width $1/2$ remain in this shell, of the form $[T^{n-r}(d)/2,(T^{n-r}(d)+1)/2)$. This is still a family of seed-dependent problems. The filter does not assert survival at every horizon for any shifted seed. It has not been shown to satisfy (1).
