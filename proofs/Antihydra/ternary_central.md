# A single central value per primitive character of conductor 3^N

This is a pointwise reduction for the original start 8, equivalently the shifted start 7. The gap at the identity is unconditional. The two estimates on the spectrum assume [Dirichlet GRH as reported by OpenAI](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L223-L245), via [Chandee, Corollary 1.1 (both parities)](https://arxiv.org/pdf/0906.4177). I have not independently audited that formalization. I do not know how to prove the required inequality at the identity.

## Test

Let $N=3k+1\ge 10$, $q=3^N$, $B=(3/2)^{N-1}$ and $\Delta=3\lfloor B/3\rfloor$. Take all binary words $b=(b_0,\ldots,b_{N-1})$ with

* initial bits $00010001$,
* last bit 1,
* exactly $k$ zeros.

No first-passage condition is imposed. Write
$$
 R(b)=-2^{-N}\sum_{i=0}^{N-1} b_i2^i3^{N-1-i}\pmod q ,
 \qquad
 C_\chi=\sum_b\big(\overline{\chi(R(b))}-\overline{\chi(R(b)+\Delta)}\big).
$$
All inverses in this expression are modular. The last bit ensures $R(b)\equiv1\bmod 3$. For a unit $u$ modulo $q$ set
$$
 Z_N(u)=\frac{3\sqrt B}{\varphi(q)}
 \sum_{\chi\bmod q}^{*} \chi(u)L(1/2,\chi) C_\chi ,
$$
where the star means primitive. Conjugation pairs the terms, giving a real result. The formula uses no zeros, derivatives, or vertical integrations of the $L$-functions.

Write $x_0=8$, $x_{i+1}=\lfloor3x_i/2\rfloor$. Let $E_N$ be the number of even $x_i$ for $i<N$, equivalently the number of odd $x_i-1$. Then
$$
 \begin{array}{ll}
 E_N=k,\ x_{N-1}\ \text{odd}:&Z_N(1)>.017,\\
 \text{otherwise}:&|Z_N(1)|<.0021 .
 \end{array} \tag{1}
$$
Thus the upper bound $Z_N(1)<.01$ for every candidate $N$ is equivalent to survival. A first failure necessarily has the first form in (1), since $3E_n-n$ starts at zero and its increments are 2 and $-1$. The initial eight bits already give survival through nine even if the ninth step costs one.

## Why the projection isolates this start

Each nonprincipal [Dirichlet series converges at the center by bounded character sums](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf#page=6). Apply orthogonality at a finite cutoff and then pass to the limit. The primitive projection on a unit $r$ is
$$
 \frac3{\varphi(q)}\sum_{\chi\bmod q}^{*}\chi(n)\overline{\chi(r)}
 =3\mathbf1_{n\equiv r\bmod q}-\mathbf1_{n\equiv r\bmod q/3},
$$
since the imprimitive characters come exactly from the next lower modulus. At $u=1$ this gives coefficients $2,-1,-1$ on the three lifts of $R(b)\bmod q/3$.

For each positive $n$ in those lifts, reverse the last $N-1$ steps by $y\mapsto(2y+b_i)/3$, starting at $n$ and ending at an integer $v$. The displayed residue makes each step integral by reduction modulo 3 and induction. Conversely $n=H^{N-1}(v)$ for $H(x)=\lfloor3x/2\rfloor$, with those prescribed parities, since $2H(x)=3x-(x\bmod2)$. We have
$$
 B(v-1)<n\le Bv,\qquad v\equiv12\bmod128 .
$$
Indeed the initial seven bits of the suffix are those of 12. Two integers giving the same seven bits differ by a multiple of $2^7$ by iteration. Each $v$ occurs at most once across all words, since $b_0$ is fixed and the forward rules determine the rest. The full lift has coefficient 2 precisely when $3\mid v$, since the extra reverse step uses $b_0=0$.

In particular $v\ge12$, so every positive $n$ in the unshifted classes exceeds $\Delta$. To check the lower boundary when translating a class, the positive numbers in the shifted classes could also come from $-\Delta<n\le0$ before translation. Such an $n$ would give an integral $v$ by the very same recursion, with $-1<v<1$, incompatible with $v\equiv12\bmod128$. Thus translation loses and gains no initial terms. End effects at the upper cutoff tend to zero. We obtain the absolutely convergent sum
$$
 Z_N(1)=\sum_v (3\mathbf1_{3\mid v}-1)\sqrt B
 \left(n_v^{-1/2}-(n_v+\Delta)^{-1/2}\right),
 \quad n_v=H^{N-1}(v),
$$
over the qualifying suffix starts only.

The term at 12 exists exactly in the first case of (1), since $H(8)=12$. Its value is at least
$$
 \frac{\Delta/B}{13^{3/2}}\ge\frac{.9}{13^{3/2}}>.0191 .
$$
All other terms together have absolute sum below
$$
 \sum_{j\ge1}(11+128j)^{-3/2}<\frac{3}{128^{3/2}}<.0021,
$$
by the derivative bound and integral comparison. This proves (1). The fixed initial bits isolate 12. For instance the shifted seed 21 has original start 22, with $H(22)=33$, outside the selected class.

## Two quantitative constraints under GRH

Let $M$ be the word count. The residues are distinct modulo $q$ by their first differing digit read from the right. The translated set is also distinct. Hence ordinary character orthogonality gives $\sum_\chi |C_\chi|^2\le 2\varphi(q)M$. Under GRH the central bound from Chandee gives $\max^* |L(1/2,\chi)|\le q^{o(1)}$. Thus
$$
 \mathbb E_{u\in(\mathbb Z/q)^*}|Z_N(u)|^2
 \le 18 BM q^{o(1)}/\varphi(q)
 \le 2^{-(1-H)N+o(N)},\quad
 H=\log_2 3-2/3 .
 \tag{2}
$$
Here $B/\varphi(q)=2^{-N}$ and $M\le\binom Nk\le 2^{HN}$. In particular the fraction of twists with $|Z_N(u)|\ge .01$ is at most $2^{-.081704\ldots N+o(N)}$. The twist $u$ is a spectral parameter, not an initial multiplier in the problem.

For a second estimate let $L=\lceil N/2\rceil$ and $J=N-L$. Split off the last $L$ bits. For either common shift $0,\Delta$, the endpoint has form $A+3^L 2^{-L}D$ where $A$ is the contribution of the suffix including the shift, $D$ is the prefix endpoint modulo $3^J$. Group by the number of zeros in the suffix. Within each group the choices are Cartesian. For primitive $\chi$ we have
$$
 \chi(1+3^L z)=\exp(2\pi i c z/3^J),\qquad 3\nmid c ,
$$
by multiplication and nontriviality on the highest subgroup. After extracting row phases the character matrix is a submatrix of the Fourier matrix of length $3^J$, with rows $c2^{-L} A^{-1}$ and columns $D$. Rows have multiplicity at most two since the last $J$ bits are recovered modulo $3^J$ and $L-J\le1$. Columns are distinct. The matrix norm is at most $\sqrt{2\cdot3^J}$. Applying it to each group and using Cauchy–Schwarz over groups yields
$$
 |C_\chi|\le 2\sqrt{2\cdot3^J(N+1)M}.
$$
It follows under GRH that **any** subset of at most $2^{.437N}$ characters contributes $o(1)$ to the normalized trace uniformly in $u$. Indeed the exponent available is
$$
 \log_2 3-\tfrac12\log_2(3/2)-\tfrac14\log_2 3-H/2
 =5/6-\tfrac14\log_2 3=.43709\ldots .
$$
Neither estimate excludes coherent contributions from a larger set at $u=1$.

## Critical tilt interpretation

One can compute $C_\chi$ as a coefficient of a product. Permit all middle bits and put $z$ on each zero. For an additive frequency $j$ let $d_i=-2^{i-N}3^{N-1-i}\bmod q$. The endpoint exponential sum has polynomial
$$
 z^6\exp\big(2\pi i j (d_3+d_7+d_{N-1})/q\big)
 \prod_{i=8}^{N-2}\left(z+\exp(2\pi i j d_i/q)\right).
$$
Multiply by $1-\exp(2\pi i j\Delta/q)$ and apply additive Fourier inversion to the conjugate character, then extract $[z^k]$. At radius $|z|=1/2$ the normalized absolute digit weights are $1/3$ on zero and $2/3$ on one, precisely the proposed tilt $2/3,4/3$ on the original even and odd inputs relative to a fair bit. In particular the count in (2) uses the corresponding entropy, with $2^{1-H}=(32/27)^{1/3}$.

## Checks and scope

[The checker](check_ternary_central.py) verifies lift arithmetic for the original orbit at candidate lengths 10 through 25 and includes several positive controls using other starting values with their own initial bits. At $N=10$ it also computes primitive central values numerically using the finite Hurwitz-zeta expansion and a character FFT. It compares against direct sums grouped by periods. The numerical checks use truncated series, not interval enclosures. The constants of (1) apply specifically to 8. For the other starts the main term changes. No computation establishes the identity-twist bound at arbitrary lengths.
