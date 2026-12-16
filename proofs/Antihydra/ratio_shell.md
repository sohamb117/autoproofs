# Which character pairs detect failure?

This calculation resolves the second moment in [the conductor series](conductor_branch.md) by the conductor of the **ratio** of two characters. It also supplies a version with independent digit weights and no stopping constraint. The pointwise estimate for seven remains open.

## Projecting pairs

Use the zero test $H_j$ and the odd character formula of the linked derivation. Write
$$
 Z_\chi=-\frac{\sqrt7}{\ln7}\sum_{\rho\text{ of }L(s,\chi)}H_j((\rho-1/2)/i)
$$
for a primitive character at $2^j$. For any function $f$ on the odd residues supported on $7\bmod32$ and changing sign under addition of $2^{j-1}$ put $a_\chi=\widehat f(\chi) Z_\chi$ with normalized Fourier coefficients. For $5\le k<j$ set
$$
 Q_{j,k}(f)=\sum_{\operatorname{cond}(\chi\bar\psi)\mid 2^k}a_\chi\overline{a_\psi}.
$$
Both indices run over primitive characters at $2^j$. The result is the sum of squares of absolute values of sums over cosets of the characters modulo $2^k$. In particular
$$
 \boxed{ Q_{j,k}(f)=2^{k-j}\sum_{t=0}^{2^{j-k}-1}|f(7+2^kt)|^2. } \tag{1}
$$
Here the sum is over the $2^{j-k}$ lifts of seven.

Indeed the full zero test produces a linear combination of $\chi(d)-\chi(d^{-1})$ for odd prime powers $7/e\le d\le7e$, with coefficient one at 7. In each coset, sum first over twists $\xi$ of modulus 32. Since $\widehat f(\chi\xi)=\overline{\xi(7)}\widehat f(\chi)$, orthogonality leaves just $\chi(7)$ in place of $Z_\chi$ after summing. For any representative $\chi$ the coset sum is thus
$$
 \chi(7)\,2^{k-j}\sum_{d\equiv7\bmod 2^k}f(d)\overline{\chi(d)}.
$$
Parseval on the kernel of reduction modulo $2^k$ gives (1). Cosets of imprimitive characters may be included with zero coefficients by the sign change. This also explains why unweighted information on zero statistics is insufficient in this calculation. Even inside each coset the arithmetic selection of seven is exact.

For the truncated zeros at $T_j=16j^2$ the change in $\sqrt{Q_{j,k}}$ is at most
$$
 2^{(k-1)/2}\|f\|_2\,96j(1+T_j^2)(3j/T_j)^{2j}
$$
by Cauchy–Schwarz within each coset, normalized Parseval and the per-character tail in the linked note. Both functions below have norm at most one. The error in either $Q$ is below $10^{-8}$ for $j\ge14$ since $Q\le(4/3)^j$, $3j/T_j\le1/64$ there and $1+T_j^2\le257j^4$.

## One exact conductor with a fixed gap

Take $f=D_j(\cdot;1)$, the signed survival indicator from the linked note. These are precisely the derivative coefficients there. Let
$$
 R_{j,k}=Q_{j,k}-Q_{j,k-1}
 =\sum_{\operatorname{cond}(\chi\bar\psi)=2^k}a_\chi\overline{a_\psi}.
$$
For every $k\ge13$ congruent to 1 modulo 3 and **every** $j>k$,
$$
 \begin{array}{ll}
 \tau(7)=k &\Longrightarrow R_{j,k}\le-(3-\sqrt5)/2<-.381,\\
 \tau(7)\ne k &\Longrightarrow R_{j,k}>-.091.
 \end{array} \tag{2}
$$
Thus the comparison with $-1/4$ works even with the truncated zeros. One may take $j=2k$, where only the fraction $2^{k-j}$ of ordered primitive pairs appears in the sum.

**Proof.** By (1) $Q_{j,k}$ is the probability of surviving through $j-1$ given the first $k$ bits of seven under uniform lifting. If already dead through $k-1$ the difference is zero. Otherwise write $h=h_{k-1}$, $l=j-1-k$, and $S_l(v)$ for the fair walk probability of staying positive from $v$ through $l$ further steps, with $S_l(0)=0$. The difference is
$$
 R_{j,k}=\pm [S_l(h+2)-S_l(h-1)]/2
$$
with minus for an even input. This is because the parent averages the two children. Coupling orders the two probabilities. Put $r=(\sqrt5-1)/2$. The extinction probability from $v$ is $r^v$ by the tree equation. For $h=1$ the magnitude is at least $(1-r^3)/2=r^2$, and the negative choice is exactly failure. Otherwise $h\equiv1\bmod3$ forces $h\ge4$. The difference is bounded by $r^{h-1}/2$ alone, but one can sharpen this to $(r^{h-1}-r^{h+2})/2=r^{h+1}$ **only at infinite horizon**. For the finite horizon the following check is needed.

When $h\ge7$, $r^6/2<.028$. For $h=4$ write $p_v(m)=v\binom{m}{(m-v)/3}2^{-m}/m$ for the first-hit law, with impossible indices zero. For $m=3+3s$ the ratio $p_6(m)/p_3(m)=2s/(2s+4)<1$ (use zero for $s=0$). Hence the finite difference for $h=4$ increases to its infinite limit $r^5<.091$. This proves (2).

## Sharp scale for averaging over lifts

Vary the distinguished lift within $7\bmod32$ by twisting each $a_\chi$ by $\chi(u)$ for $u\equiv1\bmod32$. The same projection picks $7u\bmod 2^k$. In the limit $j\to\infty$ at fixed $k$, the mean square of $R_{j,k}$ over such twists satisfies
$$
 \mathbb E_u |R_{\infty,k}(u)|^2\asymp k^{-3/2}G^{-k},\qquad G=(32/27)^{1/3}.
$$
Indeed a live parent at height $h$ contributes $r^{2h+2}$. There are exactly $M_k$ parents with height one, with $M_n=8\binom{n-5}{(n-13)/3}/(n-5)$ at admissible lengths. Any live parent at height $h$ can be finished by appending $h$ zeros, so there are at most $M_{k-1+h}$ such parents. Divide by $2^{k-6}$ and use $M_n\asymp n^{-3/2}(2/G)^n$ and $2r^2/G<1$. The lower bound uses height one alone. The fraction of failing lifts is exactly $M_k/2^{k-5}$. Even an optimal mean-square rate therefore permits exponentially many exceptional residues.

## A positive test without stopping

For a different use of (1), let $W_n=(4/3)^{n-E_n}(2/3)^{E_n}$ and take
$$
 f(d)=\mathbf1_{d\equiv7\bmod32}(-1)^{w_{j-1}}\sqrt{W_{j-1}(d)}.
$$
All words are allowed after 11101, including those that have failed. Its Fourier coefficients can be specified by independent digit weights using the inverse word formula in the linked note. Now (1) gives
$$
 Q_{j,k}(f)=W_k(7),
$$
since each remaining squared digit weight has mean one. For $k\equiv1\bmod3$ the normalized energy is at most $2^{-2/3}$ on a nonnegative balance at $k$, and at least $2^{1/3}$ on a negative balance. Thus an upper bound $Q_{2k,k}\le G^k$ at all candidate lengths $k\ge13$ would suffice. This version has positive grouped sums and avoids the first-passage condition entirely. The dependence on the higher conductor disappears in the exact projection, so averaging over $j$ alone gives no improvement.

[Tests](check_ratio_shell.py) check (1) for both weights using finite Fourier transforms and deliberately altered nuisance terms, verify the gap on all matching residues through $j=19$, and compute the twist distribution by integer counts through $k=1000$. These are prime-side tests, without numerical zero finding.
