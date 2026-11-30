# Two exact obstructions to simple main-orbit shortcuts

These are mathematical proofs, not Lean theorems in this branch. They do not
establish a complexity lower bound for arbitrary modular queries.

Let `n_0 = 4` and `n_{k+1} = F(n_k)`, where

\[
F(3q)=8q+3,\qquad F(3q+1)=8q+11,\qquad F(3q+2)=8q+12.
\]

Write \(\alpha=8/3\), \(r_k=n_k\bmod3\), and
\((d_0,d_1,d_2)=(9,25,20)\). Then

\[
3n_{k+1}=8n_k+d_{r_k}.
\]

## 1. No eventual periodicity of the residue word

Suppose the residues have period \(p>0\) after index \(N\). Composing the
same \(p\) affine branches in each block gives a fixed integer \(D\) with

\[
3^p m_{j+1}=8^p m_j+D,
\qquad m_j=n_{N+jp}.
\]

Since \(F(n)>n\), the integer differences
\(\Delta_j=m_{j+1}-m_j\) are positive. Subtracting successive block equations
and iterating yields

\[
3^{pj}\Delta_j=8^{pj}\Delta_0.
\]

Coprimality of three and eight implies \(3^{pj}\mid\Delta_0\) for every
\(j\). This is impossible for a fixed positive integer \(\Delta_0\).
Therefore the main residue word is not eventually periodic.

## 2. No fixed-order constant-coefficient recurrence for the exact counters

Suppose the exact sequence \(n_k\) eventually satisfies a fixed-order,
constant-coefficient linear recurrence, with the next term determined by
the preceding finite block. The coefficients can even be real or complex.
The sequence

\[
e_k=3n_{k+1}-8n_k=d_{r_k}\in\{9,25,20\}
\]

satisfies the same recurrence. Its finite blocks take only finitely many
values. A repeated block determines identical subsequent blocks, so
\(e_k\) must be eventually periodic. The three values identify the three
residues uniquely, contradicting Section 1.

The same argument covers a constant affine term in the recurrence: it
induces another constant affine term in the recurrence for \(e_k\), which
is still a deterministic update on finitely many blocks.

Consequently fixed finite matrix powers with a linear readout cannot produce the exact counters,
nor can a finite exponential-polynomial expression
\(\sum_i P_i(k)\lambda_i^k\) do so, even eventually. This does not exclude
digit-driven matrix products or automata, nonlinear algorithms, or formulas
which apply a nonlinearity such as a floor.

## 3. No single scaling constant with a fixed rounding offset

The scaling limit

\[
C=\lim_{k\to\infty}n_k\alpha^{-k}
\]

does exist. Indeed the scaled sequence increases, and its increments are
bounded by a summable geometric series. More precisely, the exact tail is

\[
E_k=C\alpha^k-n_k
   =\sum_{j\ge0}\frac{d_{r_{k+j}}}{3\alpha^{j+1}},
\qquad \frac95\le E_k\le5.
\]

The short exact prefix is

\[
4,\ 19,\ 59,\ 164,\ 444,\ 1187.
\]

Using the upper tail bound at index five gives

\[
C\le(1187+5)(3/8)^5=\frac{36207}{4096}.
\]

Hence

\[
\begin{aligned}
E_0-E_4
 &=440-C(\alpha^4-1)\\
 &\ge440-\frac{36207}{4096}\frac{4015}{81}
 =\frac{7535}{4096}>1.
\end{aligned}
\]

If constants \(A,\gamma\in\mathbb R\) gave
\(n_k=\lfloor A\alpha^k+\gamma\rfloor\) for every \(k\ge0\), taking the
scaling limit would force \(A=C\). Every \(E_k\) would then belong to the
same interval \([-\gamma,1-\gamma)\), of width one, contradicting the
displayed inequality. Fixed-offset ceiling and nearest-integer rounding
are excluded by the same interval-width argument.

This particular argument uses indices zero and four. It does not exclude
a rounding formula after an unspecified finite prefix, a periodic or
state-dependent rounding correction, or a more complicated decoding of
the scaling constant. No rationality, algebraicity, or transcendence claim
about \(C\) is established here.

## What the scaling limit does and does not provide

Computing \(C\) from a forward prefix through index \(K\) gives an exact
interval of width \((16/5)\alpha^{-K}\). At a requested index \(N\), scaling
that interval by \(\alpha^N\) makes its width
\((16/5)\alpha^{N-K}\). Making this certified interval narrower than one
requires \(K\ge N+2\). This particular procedure repackages forward
iteration rather than accelerating it.

That observation is about this procedure, not an algorithm-independent
lower bound. A separately established efficient representation of \(C\),
or a different modular-query method, is not ruled out. Likewise,
nonperiodicity of the full three-symbol residue word does not by itself
prove nonperiodicity of the coarser cost word, which merges residues one
and two into cost two. None of these results decides the huge prescribed
weighted index or the blank-tape halting question.
