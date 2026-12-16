# A one-conductor test for Antihydra

**Result.** The question is equivalent to a one-sided inequality for an explicit weighted sum over nontrivial Dirichlet zeros. The weights are obtained by enumerating ordered ternary forests. There is a fixed gap, with no hypothesis on survival of any other integer seed. A matching construction shows exactly why bounds that discard character phases cannot prove the inequality. This is a reduction, not a proof of non-halting. I do not claim priority.

This supersedes the sufficient prime-moment test in [the earlier note](prime_bridge.md) for isolating the start. The [reported Dirichlet GRH theorem](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean) permits the real-ordinate form below. Without it use the zeros themselves in the two resolvents. The identity is classical explicit-formula machinery and does not require a new proof of GRH.

## The input consists of forests

For $k\ge0$ set $N=10+3k$, $q=2^N$. Take all ordered forests of six full ternary trees having a total of $k$ internal nodes. In depth-first preorder write 1 for an internal node and 0 for a leaf. Prepend 1110 to this word to give bits $w_0,\ldots,w_{N-1}$. For each forest $F$ form the odd residue
$$
 r(F)=-\sum_{i=0}^{N-1} w_i 2^i3^{-i-1}\pmod q.
$$
Every inverse in this expression exists. Let $A_N$ be the resulting set, and $M_N=|A_N|$. No testing of seed 7 is needed to specify these weights. Direct enumeration is exponential.

For each primitive character $\chi$ modulo $q$, define
$$
 a_N(\chi)=\frac4q\sum_{F}\overline{\chi(r(F))}.
$$
Under GRH write $1/2+i\gamma_\chi$ for the nontrivial zeros, counted with multiplicity and including both signs of the ordinate when present. Define
$$
 Z(\chi)=\sum_{\gamma_\chi}\left(
 \frac{1}{5/2-i\gamma_\chi}-\frac{1}{3/2-i\gamma_\chi}\right),
 \qquad
 B_N=\frac{343}{6\log 7}\sum_{\chi\ \mathrm{primitive}\bmod q}a_N(\chi) Z(\chi).
$$
Each zero sum is absolutely convergent by the quadratic denominator and standard zero counting. For complex characters do not pair positive ordinates with their negatives inside a single character. Conjugate characters make $B_N$ real.

**Exact criterion.**
$$
 \boxed{\text{Antihydra never halts}\quad\Longleftrightarrow\quad
 B_{10+3k}<1/2\text{ for every }k\ge0.}
$$
If there is a first failure at $N$ then $B_N>0.753$. At each other candidate time $B_N<0.247$, including times after a first failure. All that is needed is a one-sided bound. Large negative values are allowed.

## Why these forests

Use $d=x-1$, $T(d)=\lceil 3d/2\rceil$, so $2T(d)=3d+(d\bmod 2)$. The [machine reduction](https://wiki.bbchallenge.org/wiki/Antihydra) says the initial $d$ is 7 and the balance increments by 2 on an odd term of $d$ and by $-1$ on an even term. Add one to the balance so the first failure is the first visit to zero, starting at height 1.

The first four parities are 1110 for all seeds $d\equiv7\pmod{16}$, since the corresponding terms for 7 are $7,11,17,26$. The height then equals 6. The remaining word to first zero is exactly a forest traversal. Each internal node consumes one slot and creates three, and each leaf consumes one. The number of slots stays positive until the last leaf. This gives $6+3k$ further bits. Conversely each valid word has a unique ordered forest by filling pending slots in preorder. Their number is
$$
 M_N=\frac{6}{6+3k}\binom{6+3k}{k}.
$$
For example, the generating function for one tree satisfies $U=1+zU^3$, and Lagrange inversion applied to $U^6$ gives the formula.

Inverting the affine rule for each prescribed bit gives $r(F)$, with the terminal value multiplied by a multiple of $q$. The map between words and residues is bijective because adding $2^i$ flips parity at position $i$ without changing earlier bits. Thus $A_N$ is precisely the first-hit set in the indicated residue class, and every member has final bit zero.

## The last parity bit isolates one conductor

On odd residues define
$$
 f_N(d)=\mathbf 1_{A_N}(d)-\mathbf 1_{A_N}(d+q/2).
$$
The two sets are disjoint, since the translation flips the final bit. In particular the value $+1$ is exactly a first failure, while $-1$ is a visit to height 1 just before the last step followed by a rise. The function is supported on $7\pmod{16}$. On odd inputs translation by $q/2$ is multiplication by $1+q/2$. Its sign action kills every character factoring through $q/2$. For a primitive character the action is $-1$, and Fourier inversion gives exactly
$$
 f_N(d)=\sum_\chi a_N(\chi)\chi(d),\qquad
 \sum_\chi|a_N(\chi)|^2=4M_N/q.
$$
Here and below the sum is over primitive characters of this single modulus. Both $f_N(1)$ and $f_N(-1)$ vanish, so the sum of coefficients separately for each character parity is zero.

## Turning the zeros into one signed prime statistic

For a primitive character of parity $e$, put
$$
 \xi_\chi(s)=(q/\pi)^{(s+e)/2}\Gamma((s+e)/2)L(s,\chi).
$$
The [Dirichlet functional equation](https://dlmf.nist.gov/25.15) gives the usual entire completion for these nonprincipal characters. Subtracting its Hadamard logarithmic derivatives at 3 and 2 cancels the constant and the convergence terms, giving $Z(\chi)$. This uses $1/(3-\rho)-1/(2-\rho)$ without GRH. The conductor term cancels. The gamma term depends only on $e$ and disappears by the two parity sums above. Finally the Euler product in the absolutely convergent half-plane gives
$$
 \frac{L'}{L}(3,\chi)-\frac{L'}{L}(2,\chi)
 =\sum_{d\ge2}\Lambda(d)\chi(d)(d^{-2}-d^{-3}).
$$
Here $\Lambda(p^a)=\log p$ and the other values vanish. Therefore with $w(d)=\Lambda(d)(d-1)/d^3$,
$$
 \boxed{B_N=f_N(7)+\frac{1}{w(7)}\sum_{d\ge23,\ d\equiv7\ (16)} w(d) f_N(d).}
$$
No zero approximation or interchange of a conductor limit is involved. In particular the multiplier $343/(6\log7)$ is $1/w(7)$.

The total absolute contribution after 7 is less than $0.247$. For $23\le d\le1015$ the normalized positive mass is below $0.232$. For subsequent terms the decreasing function $\log x/x^2$ gives an upper bound $(1+\log1015)/(16\cdot1015\cdot w(7))<0.015$. The [verification code](forest_trace.py) certifies both rational comparisons by enclosing the logarithms between rational numbers using the series for $2\operatorname{atanh} z$ after stripping powers of two. This proves the gap and both implications.

## A phase obstruction

For any $b\equiv1\pmod{16}$ replace $a_N(\chi)$ by $a_N(\chi)\chi(b)$. The same proof works with $f_N(bd)$ in place of $f_N(d)$, since the support and both vanishing conditions remain intact. Take any $r\in A_N$ and $b\equiv r/7\pmod q$. Then $b\equiv1\pmod{16}$ and the new trace is above $0.753$. Replacing $b$ by $b+q/2$ negates it. These examples have exactly the same zeros, character coefficient magnitudes, support in conductor, and coefficient norms as the original test. Thus **an upper bound uniform under these phase changes cannot prove the desired bound**. This does not rule out phase-sensitive uses of GRH, or any logical implication using further structure of the particular coefficients.

The obstruction persists with many initial bits fixed. If seed 7 has survived $L$ steps, $4\le L\le (N-1)/3$, the current height $h\le 1+2L\le N-L$. The difference $N-L-h$ is a multiple of 3. Append $(N-L-h)/3$ ones followed by enough zeros to hit exactly at $N$. This gives $r\in A_N$ congruent to 7 modulo $2^L$. Hence the two contrasting multipliers can both equal 1 modulo $2^L$.

One can quantify the distinction between mean square and a point. On uniform $b\equiv1\pmod{16}$, multiplication by any $d\equiv7\pmod{16}$ hits each odd residue of that class uniformly. Thus $\mathbb E_b |f_N(bd)|^2=32M_N/q$. By the triangle inequality in $L^2$, the trace has root mean square at most $1.247\sqrt{32M_N/q}$, exponentially small. Yet a fraction exactly $16M_N/q$ of these multipliers gives a trace over $1/2$. This makes the exceptional set quantitatively explicit, without GRH.

## Checks and limits

Run `python3 forest_trace.py` with NumPy. The small cases enumerate the forests, compare their residues to direct first-hit simulation over a full residue class, verify spectral support and norm numerically, and compare the trace computed via completed logarithmic derivatives against a truncated prime sum. The L-function calculation uses Fourier transforms of Euler–Maclaurin estimates of progression sums. It is numerical and does not enumerate zeros or check GRH.

| $N$ | Forests | Original trace | Multiplier | Translated trace |
|---:|---:|---:|---:|---:|
|10|1|0.006373|753|1.000118|
|13|6|0.166805|7025|1.000210|
|16|33|−0.000936|28913|0.999984|
|19|182|−0.000751|33|1.000000|

The unresolved step is to bound the signed trace at $b=1$ for all later $N$. This exact reduction still encodes the orbit. It is not an efficient simulation algorithm. The location of the zeros alone has not given the required cancellation.
