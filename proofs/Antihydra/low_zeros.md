# A fixed low-zero interval for the seed seven

Research proof for review. I assume Dirichlet GRH as in the [reported OpenAI statement](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). The reduction uses its critical-line conclusion for every primitive character modulo a power of two under consideration. I have not audited that formalization.

## A sufficient sign estimate and a two-sided test

Set $T(d)=\lceil3d/2\rceil$. Start height at one, add $3(d\bmod2)-1$ before each step, and call the first zero height a first hit. For $N\equiv1\bmod3$, $N\ge10^6$, set
$$
 q=2^N,\quad L=\lfloor N/2\rfloor,\quad P=2^L,\quad T_0=1/6,\quad R=N/2.
$$
Let $A$ be the [first-hit forest residues](primitive_trace.md) modulo $q$ whose representatives are $7\bmod P$. This selection is on the initial bits alone. For example one can compute the common first $L$ steps, then use every legal completion in the parity inversion formula. If the prefix already hit or no completion exists, take $A$ empty. Write $M=|A|$ and
$$
 f(d)=\mathbf1_A(d)-\mathbf1_A(d+q/2),\qquad
 a_\chi=\frac4q\sum_{r\in A}\overline{\chi(r)}
$$
for primitive $\chi\bmod q$. Define the real weighted count
$$
 C_N(t)=\sum_{\chi\ \mathrm{primitive}\bmod q}
 \Re(a_\chi)\ \#\{\rho_\chi=1/2+i\gamma_\chi:|\gamma_\chi|\le t\}.
$$
Include multiplicities and any central zeros.

**Necessary condition for a first hit of seven at $N$.** For some $0\le t\le 1/6$,
$$
 \boxed{C_N(t)<-\frac{1}{4000\sqrt N}.} \tag{1}
$$
Thus ruling out this negative excursion at each remaining candidate would suffice for non-halting. The weights sum to zero, so one may subtract a common reference count from every character count. A proof must control how the counts vary with the forest coefficients. I do not have this sign estimate.

There is a separate test that is both necessary and sufficient. Set
$$
 g(x)=\mathbf1_{|x|\le R}I_0(T_0\sqrt{R^2-x^2}),\qquad G=g*g,\qquad
 W(t)=4\left(\frac{\sinh(R\sqrt{T_0^2-t^2})}{\sqrt{T_0^2-t^2}}\right)^2 .
$$
Use zero outside the interval in the definition of $g$ and continuity or analytic continuation for $W$. Put $D=(\ln7)G(\ln7)/\sqrt7$. Then
$$
 \boxed{\left|-\frac1D\int_{[0,1/6]} W(t)\,dC_N(t)-f(7)\right|<e^{-.006N}.} \tag{2}
$$
In particular seven first hits at $N$ if and only if the normalized negative integral exceeds $1/2$. All ordinates outside this fixed interval have been removed. The number of characters is still exponential and the precision in the signed sum matters. Constructing the coefficients uses no decision about the orbit of seven after step $L$.

## Why the prefix matters

If the common initial height after $L$ steps is $h>0$ and the prefix survives, the $m=N-L$ remaining letters have $(m-h)/3$ ones. Thus
$$
 M\le \binom m{(m-h)/3}\le 2^{H m}\le e^{.319 N},
 \qquad H=\log_2 3-2/3.
$$
The first inequality is for feasible counts. The second follows from the binomial expansion with success probability $1/3$. The final parity is zero at a first hit and adding $q/2$ flips just that last parity. The two sets are disjoint. The character expansion of $f$ on odd residues is $\sum a_\chi\chi$ since the half-period shift acts by $-1$ precisely on the primitive characters. Parseval gives $\sum|a_\chi|^2=4M/q$, so $\sum|a_\chi|\le\sqrt{2M}$ even using all odd characters in the Cauchy bound. Since $f(1)=f(-1)=0$, both parity sums of the coefficients vanish.

## Transform and explicit formula

With transform $\int g(x)e^{itx}\,dx$, the transform of $G$ is $W$. To see this integrate $\exp(R T_0 v_1+iRt v_3)$ over the uniform unit sphere in three dimensions. At fixed $v_3=x/R$ the circular average of the first factor is $I_0(T_0\sqrt{R^2-x^2})$ by the [integral representation](https://dlmf.nist.gov/10.32). By rotation for a real vector, then analytic continuation, the spherical mean equals $\sinh(R\sqrt{T_0^2-t^2})/(R\sqrt{T_0^2-t^2})$. Multiply by $2R$ and square.

The explicit formula after summing characters is
$$
 \sum_\chi a_\chi\sum_{\rho_\chi}W(\gamma_\chi)
 =-\sum_{\substack{d\ge 2\\d\ \mathrm{odd}}}
 \frac{\Lambda(d)}{\sqrt d}\,G(\ln d)\,[f(d)+f(d^{-1})]. \tag{3}
$$
Here inversion is modulo $q$. For details use the [completed Dirichlet functional equation](https://dlmf.nist.gov/25.15) and integrate $W((s-1/2)/i)$ times the logarithmic derivative of the completion on the lines 2 and $-1$. After reflection the integral is the sum on the line 2 for $\chi$ and $\bar\chi$, since $W$ is even. The conductor and gamma terms cancel by the two parity sums. The Euler series for $L'/L$ has a minus sign and inversion gives $d^{-1/2}G(\ln d)$, by shifting the transform back to the real line. The test is entire and decays quadratically on each fixed horizontal strip. The contour shift can use heights avoiding all zero ordinates by $\gg_q 1/\ln(|t|+2)$ from the standard local count and logarithmic derivative estimates, or the Guinand–Weil formula directly. The sum is real by pairing conjugate characters, without assuming symmetry inside a complex character.

## Explicit errors

First,
$$
 D\ge e^{T_0 N}/(100\sqrt N),\qquad
 0\le G(x)\le N\exp(T_0\sqrt{N^2-x^2})\quad(|x|\le N).
$$
For the lower bound integrate over $0\le y\le\sqrt N$ in the convolution at $\ln7$. Both arguments have magnitude at most $\sqrt N$. In each circular integral use angles $[0,1/\sqrt N]$. Then $T_0\sqrt{R^2-N}\cos(1/\sqrt N)\ge N/12-1/2$, by $\sqrt{1-z}\ge1-z$ and $\cos x\ge1-x^2/2$. Each factor is at least $e^{N/12-1/2}/(\pi\sqrt N)$. The upper bound follows from $I_0(z)\le e^z$ for real $z\ge0$ and concavity of the semicircle.

**Primes below $q$.** The direct term at $d=7$ is exactly $-Df(7)$. All other direct terms are supported on $d\equiv7\bmod P$, $d\ge P+7$. Inverse terms require $7d\equiv1\bmod P$ and thus $d\ge P/7$. In particular there is no inverse term at 7. In either list below $q$ there are at most $2M$ integers, spaced by at least $P$. The $i$th after removing the direct 7 is at least $iP/7$ in its list. Using $\Lambda(d)\le N$ the combined absolute error before normalization is at most
$$
 4N^2 e^{T_0N}\sqrt{14M/P}.
$$

**Primes at least $q$.** Each full period of length $q$ contains at most $4M$ terms with multiplicity. On $[e^s,e^{s+1})$ intersected with $[q,e^N]$, for integer $s\ge\lfloor\ln q\rfloor$ there are at most $40M e^s/q$ terms since the interval meets at most $e^{s+1}/q+2$ periods. Hence the combined error is at most
$$
 40(N+1)N^2(M/q)\exp\big(N\sqrt{1/4+T_0^2}\big)
$$
by $s/2+T_0\sqrt{N^2-s^2}\le N\sqrt{1/4+T_0^2}$. Larger logarithms are outside the support.

**Omitted zeros.** For real $|t|>T_0$ the sine formula gives $W(t)\le 2N^2/(1+t^2)$ by separating $|t|\le1$ and $|t|>1$. For each primitive character under GRH,
$$
 \sum_\gamma\frac{3/2}{9/4+\gamma^2}
 =\tfrac12\ln(q/\pi)+\tfrac12\psi((2+e_\chi)/2)+\Re L'/L(2,\chi)\le N .
$$
This is the [real-part explicit formula](https://www.cs.uleth.ca/~kadiri/articles/explicit_zerofree_regions_for_dirichlet_l_functions.pdf#page=21), with $e_\chi$ the parity, $\psi$ the digamma function. It also follows by subtracting the two completed logarithmic derivatives at 2 and $-1$ using Hadamard factorization and reflection. The digamma term is bounded by one and the Euler series by $\sum_{d\ge2}(\ln d)/d^2<2$. Consequently $\sum_\gamma(1+\gamma^2)^{-1}\le 2N$. The omitted part costs at most $4N^3\sqrt{2M}$ before normalization.

After division by $D$, the three errors together are below $10^6 N^4 e^{-.0071N}<e^{-.006N}$. Indeed the three exponential savings are at least $(.3465-.319)/2$, $.693-.319+1/6-\sqrt{10}/6$, and $1/6-.319/2$ respectively, allowing a constant factor for the floor in $L$. This proves (2).

Finally $W$ is nonnegative and decreasing on $[0,T_0]$, with $W(0)\le36e^{T_0N}$. If (1) fails, summation by parts, including the atom at zero if present, gives $\int W\,dC_N\ge-W(0)/(4000\sqrt N)\ge-.9D$. This contradicts (2) when $f(7)=1$.

## Simultaneous sign requirements in disjoint intervals

There is no need to center the test only at ordinate zero. For integers $0\le k\le\lfloor e^{.001N}\rfloor$ put
$$
 u_k=k\pi/\ln 7,\qquad
 C_{N,k}(t)=\sum_{\chi}\Re(a_\chi)\#\{\gamma_\chi:|\gamma_\chi-u_k|\le t\}.
$$
The intervals of radius $1/6$ about these centers are disjoint. For **every** such $k$,
$$
 \left|\frac{(-1)^{k+1}}D\int_{[0,1/6]} W(t)\,dC_{N,k}(t)-f(7)\right|<e^{-.004N}.
$$
In particular a first hit forces, in every one of these windows, some radius $0\le t\le1/6$ with
$$
 (-1)^{k+1} C_{N,k}(t)>1/(4000\sqrt N).
$$
The sign alternates because the chosen prime is exactly 7.

Indeed use $G(x)\cos(u_k x)$ in (3). Its transform is the average of $W(t-u_k)$ and $W(t+u_k)$. After summing over characters, conjugation pairs the two windows, so the retained integral is the real part of the positive-center sum alone. The direct prime at 7 gains the factor $(-1)^k$, and the other prime bounds only improve in absolute value. Since
$$
 \frac1{1+(\gamma-u_k)^2}\le\frac{2(1+u_k^2)}{1+\gamma^2},
$$
the omitted zero estimate increases by at most $10e^{.002N}$. The bound $10^7N^4e^{-.0051N}<e^{-.004N}$ suffices. Summation by parts is unchanged. These conditions are strongly correlated through the prime sum, so it would be invalid to multiply probabilities for separate windows.

[The checker](check_low_zeros.py) verifies numerical margins by rational bounds, compares finite forest sizes and residue spacing at ten small half prefixes, checks direct and inverse character inversion numerically with three shorter prescribed prefixes, tests the transform by quadrature, and checks seven through one million steps by integer arithmetic. It does not compute the Dirichlet zeros or certify the requested sign at larger horizons.
