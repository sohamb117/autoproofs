# Three forests retain the answer modulo three

I obtain a uniform exponential cancellation estimate for the primitive character coefficients in [the first-failure test](primitive_trace.md). It implies a last-bit equidistribution estimate for products of three independent forests. The small signed discrepancy still knows the answer through a congruence. The missing step is an exact congruence for that discrepancy. Neither the estimate nor the GRH specialization below proves it.

## Objects

Let $N=10+3k$, $q=2^N$, $A=A_N$, $M=|A|$ as in the [single-forest derivation](primitive_trace.md). Explicitly, take six ordered full ternary trees with $k$ internal nodes in total, label the internal nodes 1 and leaves 0 in preorder, and prepend 1110. For the resulting word $w$, put
$$
 r(w)=-\sum_{i=0}^{N-1}w_i2^i3^{-i-1}\pmod q.
$$
The residues $A$ are distinct, all $7\pmod{16}$. These are the seeds $d\equiv7\pmod{16}$ for which the walk with height initially 1 and increments $3(d\bmod 2)-1$ under $d\mapsto\lceil3d/2\rceil$ first hits zero at $N$. In particular 7 is in $A$ exactly for a first failure of Antihydra. We have
$$
 M=\frac6{N-4}\binom{N-4}{k}
   =\Theta(N^{-3/2}2^{HN}),\qquad H=\log_2 3-2/3=0.9182958\ldots.
$$

## Primitive characters see cancellation inside one forest

Set $L=\lceil N/2\rceil$, $R=N-L$. Group words by the height $h$ at the cut after $L$ bits. The allowed prefixes $U_h$ and suffixes $V_h$ combine freely within that group. Write $m_h=|U_h||V_h|$ and $J$ for the number of nonempty groups. Then $\sum_h m_h=M$ and $J\le R$, since the suffix needs at least $h$ steps. For every primitive character $\chi$ modulo $q$,
$$
 S_\chi=\sum_{a\in A}\overline{\chi(a)},\qquad
 |S_\chi|\le B:=\sum_h\sqrt{2^{L-4}m_h}\le\sqrt{J2^{L-4}M}.
 \tag{1}
$$
The saving relative to $M$ is $O(N^{5/4}2^{-(H/2-1/4)N})$, with exponent about $0.20915$.

**Proof.** Write $u$ for the prefix residue computed modulo $q$ and $v$ for the suffix residue computed modulo $2^R$. Concatenation gives $u+2^L3^{-L}v$. On $1+2^L z$ the character is additive in $z$ because $2L\ge N$. Its conjugate is $\exp(2\pi i c z/2^R)$ with $c$ odd by primitivity. Thus after removing the unit row phase $\overline{\chi(u)}$ the matrix for each group is
$$
 \exp(2\pi i c 3^{-L}u^{-1}v/2^R).
$$
All row frequencies $c3^{-L}u^{-1}$ are the same modulo 16. Subtract that common residue and factor the resulting column phases out. The remaining matrix is a submatrix, possibly with repeated rows, of the unnormalized Fourier matrix of length $2^{R-4}$. Frequencies have multiplicity at most $2^{L-R}$ since distinct prefixes give distinct residues modulo $2^L$. Column indices are distinct modulo $2^{R-4}$: the last three bits of any first-hit word must be zero, since a 1 at positive height would require at least three following zeros. At fixed $h$ the suffix has a fixed bit count, so its fourth-last bit is determined by the preceding bits. And suffix residues modulo $2^{R-4}$ determine those preceding bits by the parity bijection. The matrix therefore has operator norm at most $\sqrt{2^{L-R}2^{R-4}}$. Apply it between unit-modulus vectors of lengths $|U_h|$ and $|V_h|$, then sum and use Cauchy–Schwarz. This estimate does not use GRH.

## A pointwise estimate after taking three products

Let $C(g)$ count ordered triples in $A^3$ whose product is $g\bmod q$, and let $D(g)=C(g)-C(g+q/2)$ for odd $g$. Multiplication by $1+q/2$ adds $q/2$ on odd residues. Thus
$$
 D(g)=\frac4q\sum_{\chi\ \mathrm{primitive}\bmod q} S_\chi^3\chi(g).
$$
By orthogonality, $\sum_{\chi\ \mathrm{primitive}}|S_\chi|^2=qM/4$. In fact $A$ and $A+q/2$ are disjoint since the last parity bit is flipped. Consequently
$$
 |D(g)|\le BM,\qquad
 \frac{q|D(g)|}{M^3}\le\frac{qB}{M^2}
 =O\left(N^{11/4}2^{-(3H/2-5/4)N}\right).
 \tag{2}
$$
Here $3H/2-5/4=0.12744\ldots$. This controls the difference at the last bit uniformly, including at $g=343$. It does not assert uniformity of the lower bits or relative control in a fiber with tiny total mass.

**Exact retention of the target.** Rotate each triple cyclically. Every orbit has size three except a constant triple. Cubing permutes the odd residues since their group has power-of-two order. Thus
$$
 D(343)\equiv \mathbf1_A(7)-\mathbf1_A(7+q/2)\pmod3.
$$
The second cube is $343+q/2$ modulo $q$ because $3\cdot7^2$ is odd. At most one indicator can be one. The condition to prove is therefore
$$
 \boxed{D(343)\not\equiv1\pmod3\quad\text{for all }N=10+3k.}
$$
In particular, proving that the discrepancy always vanishes modulo three would impose an extra condition on near failures. The residue 2 is allowed.

## Connecting the improved estimate to the zero sum

For $s=2N$, define
$$
 Z_s(\chi)=\sum_{\rho_\chi}\left(\frac1{s+1-\rho_\chi}-\frac1{s-\rho_\chi}\right),\qquad
 w_s(d)=\Lambda(d)(d^{-s}-d^{-s-1}).
$$
The [reported Dirichlet GRH result](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean) allows the use of $\rho_\chi=1/2+i\gamma_\chi$ in this expression. The same completed logarithmic derivative calculation as for the single forest gives
$$
 Y_N=\frac4{q\,w_s(7)}\sum_{\chi\ \mathrm{primitive}}S_\chi^3\chi(49)Z_s(\chi)
 =\sum_{d\equiv7\ (16),\ d>0}\frac{w_s(d)}{w_s(7)}D(49d).
$$
Indeed $49\equiv1\pmod{16}$, and $D$ is supported on $7\pmod{16}$, hence $D(49)=D(-49)=0$ and the parity-dependent gamma terms cancel. Equation (2) gives $q|Y_N|/M^3\ll N^{11/4}2^{-0.12744N}$. More importantly,
$$
 |Y_N-D(343)|\le M^2(7/23)^{s-2}\frac{7}{6}\frac{49}{\log7}
 \sum_{d\ge23}\frac{\log d}{d^2}<1/2.
$$
To see this, at most $M^2$ triples give any specified product. Bound the sum by $(1+\log22)/22$, $M^2\le4^N$, and use $N\ge10$. The bound decreases geometrically. Thus the **nearest integer** to $Y_N$ can be used in the boxed congruence. This is an exact rounding statement about the mathematical sum. Direct evaluation by subtracting logarithmic derivatives at large $s$ is ill-conditioned in floating point.

## What still prevents a conclusion

The right side of (2) is exponentially small relative to the mean scale $M^3/q$, which is itself exponential. The absolute bound $BM$ grows. In particular one cannot round that bound to zero. This is also a genuine limitation of norm estimates. Replacing $A$ by $b^{-1}A$ with $b\equiv1\pmod{16}$ leaves all coefficient magnitudes unchanged. Taking $b=r/7$ for $r\in A$ forces the forbidden residue 1, and replacing $b$ by $b+q/2$ forces residue 2. A proof still needs information distinguishing the unshifted phases.

## Independent checks

Run `python3 triple_check.py` with NumPy. The script checks the split, the Fourier norm bound, and the congruence on every group element by rounded FFT at the tested sizes. It also computes $D(343)$ using exact integer arithmetic by counting pairs and looking up the required third element. It enumerates all triples through $N=19$ as a cross-check. The table's two middle columns are numerical. The last column is exact.

| $N$ | $M$ | Maximum $\lvert S_\chi\rvert/M$ | Bound capped at one | $D(343)$ |
|---:|---:|---:|---:|---:|
|10|1|1.00000|1.00000|0|
|13|6|0.87883|1.00000|0|
|16|33|0.49517|1.00000|0|
|19|182|0.22232|0.98656|3|
|22|1,020|0.10482|0.65418|−465|
