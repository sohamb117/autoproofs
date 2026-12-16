# Antihydra and effective abc

This is a partial reduction. The two-block estimate below assumes the effective abc statement reported by OpenAI. The final analytic criterion is unconditional as an implication. I have no proof of its hypothesis or claim of priority.

## The orbit

Write $x_0=8$, $e_j=x_j\bmod 2$, $2x_{j+1}=3x_j-e_j$. The balance after $N$ steps is $2N-3\sum_{j<N}e_j$. A first failure has $N=3k+1$ and $2k+1$ odd terms. In particular one need only test lengths congruent to 1 modulo 3. See the [machine reduction](https://wiki.bbchallenge.org/wiki/Antihydra).

## An effective restriction on adjacent repetitions

Suppose the parity word starting at index $t$ consists for $r$ steps of a periodic pattern of period $p$, then for $s$ steps of a pattern of period $q$. Partial copies at either end are allowed. For every rational $\delta>0$,
$$
r+s\le (1+\delta)t\log_2(3/2)+2(1+\delta)(p+q)\log_2 3+ C_\delta .
$$
Here $C_\delta$ is effective given [OpenAI's effective abc bound](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/README.md). Its practical size has not been assessed.

**Proof.** At the junction $m=t+r$, extend each pattern periodically in both directions. For any extended pattern $b$, the bounded reference solution is
$$
z_i=\sum_{h\ge0} b_{i+h}2^h/3^{h+1}.
$$
It lies in $[0,1]$, follows the same affine rule with prescribed digits, and has denominator dividing $3^p-2^p$ for period $p$. Write the two junction values as $a/A,b/B$ with $A=3^p-2^p$, $B=3^q-2^q$. Both denominators are coprime to 6. Subtracting the reference solutions from the integer orbit gives
$$
Ax_m-a=3^r u,\qquad Bx_m-b=2^s v
$$
for positive integers $u,v$. Indeed over the left block the difference multiplies by $(3/2)^r$, and over the right block by $(3/2)^s$.

Put $X=x_m$, $U=B3^r u$, $V=A2^s v$. Their difference is $Ab-Ba$. If it vanishes, $2^s3^r\mid U\le ABX$. Otherwise divide by $g=\gcd(U,V)$ and apply abc to the smaller term plus the absolute difference. The radical is at most $6ABuv|U-V|/g$. Since $\max(U,V)\ge ABX/2$, $|U-V|\le AB$ and $uv\le ABX^2/(3^r2^s)$, taking $\epsilon=\delta/(3+3\delta)$ and $\eta=\epsilon/(1+\epsilon)$ gives
$$
3^r2^s\le 6(2K_\epsilon)^{1/(1+\epsilon)}(AB)^{2+\eta}X^{1+\eta}.
$$
Here $g^{-\eta}\le1$. Substitute $X\le8(3/2)^{t+r}$, take binary logs, and absorb $\eta r\log_2(3/2)$ on the left. The chosen $\epsilon$ ensures $(2+\eta)/(1-\eta\log_2(3/2))\le2(1+\delta)$ and the analogous bound for $1+\eta$. Take $K_\epsilon\ge1$.

**Consequence.** For a hypothetical late failure at $N$, take its last $N-\lfloor N/2\rfloor$ digits. With $\delta=1/100$ any two-piece periodic description must have $p+q\ge0.063N-O(1)$, by substitution. Thus even a split chosen after seeing the data cannot give two short periods. This excludes simple repetitive explanations for a late crash. An irregular word can have high odd density. For example independent digits with odd probability $3/4$ almost surely have this density and avoid all such short descriptions eventually. There are only $O(N^3)2^{0.063N}$ descriptions, each of probability at most $(3/4)^{N/2}$, a summable bound. This example concerns words, not the orbit of 8.

## A sufficient test using just eight frequencies

Set $d_j=x_j-1$ and $K=\lim_j(2/3)^j d_j$. Telescoping gives
$$
K(3/2)^j=d_j+f_j,\qquad f_j=\sum_{h\ge0}(1-e_{j+h})2^h/3^{h+1}.
$$
Neither digit can persist forever, since an infinite constant tail would force $x_j$ or $x_j-1$ divisible by all powers of 2. Thus $0<f_j<1$. Put $s_j=\sin(\pi K(3/2)^j)$. Its sign is positive precisely for odd $x_j$.

For $p=(1+s)/2$ define
$$
P(s)=\sum_{k=4}^7 {7\choose k} p^k(1-p)^{7-k}+\tfrac12(1-s^2)^4.
$$
For $s\ge0$, the missing binomial tail is at most $64p^3(1-p)^4\le128p^4(1-p)^4$, by bounding each monomial and summing coefficients. For negative $s$ the polynomial is nonnegative. Hence $e_j\le P(s_j)$. Its constant Fourier coefficient as a function of the angle is $1/2+35/256=163/256$, by symmetry and the mean of the eighth power of cosine.

**Open sufficient lemma.** For every $N>10^6$ with $N\equiv1\pmod3$, prove
$$
\sum_{j<N}\big[P(\sin(\pi K(3/2)^j))-163/256\big]\le (23/768)N.
$$
This single one-sided bound implies non-halting together with the exact finite check. It allows a linear error and involves only harmonics 1 through 8. Full equidistribution would be an inappropriate target. The recurrence forces $\{K(3/2)^j\}<2/3$ for even $d_j$, so the phases modulo 2 miss an interval. The constant coefficient is only a convenient normalization.

## Where GRH falls short

For any length $N$, parity words correspond bijectively to residues modulo $2^N$. Adding $2^k$ preserves the first $k$ bits and changes the next iterate by $3^k$, flipping bit $k$. For seeds $x_0=1+\ell$ with odd prime $\ell$, the target is $\ell=7$. Dirichlet GRH estimates prime counts in each admissible class, but the class of 7 already fixes the entire word. More precisely, if $B$ odd classes give a bad prefix, character orthogonality and Cauchy–Schwarz give a weighted prime-power count up to $Y$ of
$$
BY/2^{N-1}+O(\sqrt{BY}\log^2(2^NY)).
$$
Use the usual GRH character-sum bound and Parseval for the class indicator. This estimates the population without locating 7. The sine phases above are evaluated at one specific real constant, with no prime variable to average. See [OpenAI's GRH statement](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean).

## Computation

Run `python3 check.py`. Integer arithmetic checks all prefixes through one million. The polynomial diagnostic uses floating point and 110 tail digits, with truncation error in each fractional part at most $(2/3)^{110}$ before rounding. The maximum observed polynomial average from 1,000 through one million was about 0.573861 at 1,176. This is evidence only. The [community simulation](https://wiki.bbchallenge.org/wiki/Antihydra) reaches much farther for the original balance.
