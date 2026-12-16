# From the critical tilt to a series indexed by primitive conductors

The result below is an equivalence. Proving the singularity for seven is open. No higher abc estimate or assumption about random zeros enters the proof.

## First-hit coefficients and continuation

Write $d_0=d$, $w_i=d_i\bmod 2$, $d_{i+1}=(3d_i+w_i)/2$, $h_m=1+3\sum_{i<m}w_i-m$ and $\tau$ for the first zero of $h$. Use the [first-hit forests](odd_trace.md) with prefix 11101. These encode the starts $d\equiv7\bmod32$ with height eight at step five. For $N=13+3k$ append the preorder words of all forests of eight full ternary trees with $k$ internal vertices, encoding internal vertices by 1 and leaves by 0. Each word produces one distinct residue
$$
 -\sum_{i<N}2^i3^{-i-1}w_i\bmod 2^N.
$$
Indeed switching the first differing bit at index $i$ changes the residue by an odd multiple of $2^i$. The affine recurrence gives this inverse formula. Denote the set by $A_N$, empty for other lengths. Pending vertices count the height, so these are exactly the prescribed first hits.

For each primitive character of conductor $2^j$, $j\ge6$, use
$$
 C_{j,\chi}(z)=\sum_{N\ge j}z^N 2^{1-N}\sum_{d\in A_N}\overline{\chi(d)}.
$$
The forest count $8\binom{N-5}{k}/(N-5)$ follows by Lagrange inversion. Stirling gives convergence for $|z|\le G=(32/27)^{1/3}$ with coefficients $O(G^{-N}N^{-3/2})$.

On odd residues modulo $2^j$ define
$$
 D_j(d;r)=\mathbf1_{d\equiv7\bmod32,\ \tau(d)\ge j}
 (-1)^{w_{j-1}}r^{h_{j-1}-1},
$$
interpreted as zero off the indicated set. Hats denote Fourier coefficients with normalized counting measure and conjugated character. Adding $2^{j-1}$ flips just the last bit of the prefix. Consequently $D_j$ has only primitive Fourier components.

Put $z(r)=2r/(1+r^3)$. Then as germs at zero
$$
 \boxed{ C_{j,\chi}(z(r))=\tfrac12 z(r)^j(1-r^3)\widehat D_{j,\chi}(r). } \tag{1}
$$
To prove this, take a uniform odd 2-adic input. After the first bit the rest are independent fair bits by the residue bijection. One pending tree has hitting generating function $r=z(1+r^3)/2$ on the small branch. From $h$ pending trees the function is $r^h$. On a live prescribed prefix of length $j-1$ the conditional generating function changes from $z^{j-1}r^h$ to $z^jr^{h-1}$ or $z^jr^{h+2}$ according to the next bit. The difference is exactly the function on the right of (1) before Fourier transformation. Already stopped prefixes give zero difference. The previous conditional expectation is orthogonal to primitive characters, as are hits before $j$. This proves (1) and gives its rational continuation in $r$ for each fixed character.

At the simple turning point $r_*=2^{-1/3}$ we have $z=G$ and, writing $E_m=\sum_{i<m}w_i$,
$$
 G^m r_*^{h_m-1}=(4/3)^{m-E_m}(2/3)^{E_m}.
$$
Thus the two weights arise at the branch point. At $z=1$ the small branch is $(\sqrt5-1)/2$. Going around $G$ interchanges the two positive branches, reaching $r=1$ at $z=1$. There $z'(1)=-1/2$, so
$$
 \boxed{\tfrac13 C'_{j,\chi,\mathrm{large}}(1)=\widehat D_{j,\chi}(1).} \tag{2}
$$
The derivative is with respect to $z$. It removes the height factor altogether.

This procedure continues each coefficient separately. In particular at seven the finite identity is
$$
 z^5r^8+\tfrac12(1-r^3)\sum_{j=6}^m z^jD_j(7;r)
 =z^{\min(m,\tau)}r^{h_{\min(m,\tau)}}.
$$
On the small branch at $z=1$ the unresolved term is $r^{h_m}$ while alive. Survival alone supplies no estimate forcing it to zero. No interchange of infinite sums over horizons and conductors is used here.

## A zero sum with an entire error series

Let $a=\ln7$, $\operatorname{sinc}u=\sin(u)/u$ with value one at zero, and put
$$
 P_j(t)=\operatorname{sinc}(t/(2j))^{2j},\qquad
 H_j(t)=\frac{2\pi P_j(t)}{\int_{\mathbb R}P_j(v)\,dv}\,2i\sin(at),\qquad T_j=16j^2.
$$
Define, with nontrivial zeros counted with multiplicity,
$$
 b_j=-\frac{\sqrt7}{3a}\sum_{\chi\ {\rm primitive}\bmod 2^j}
 C'_{j,\chi,\mathrm{large}}(1)
 \sum_{\rho\text{ of }L(s,\chi),\ |\Im\rho|\le T_j}
 H_j((\rho-1/2)/i),\qquad
 B(y)=\sum_{j\ge6} b_j y^{j-6}.
$$
Each primitive character occurs at one level only. Under Dirichlet GRH the inner argument is the signed ordinate. Full complex zeros give the unconditional version.

Use the odd explicit formula derived in [the earlier trace](odd_trace.md#the-forest-and-the-functional-equation). This test decays as $O_j((1+|t|)^{-2j})$ on fixed horizontal strips, sufficient for the same contour shift. The normalized transform $K_j(x)=\int P_j(t)e^{-itx}dt/\int P_j(t)dt$ has value one at zero and support in $[-1,1]$ by convolution of $2j$ boxes of half-width $1/(2j)$. By (2) and primitive Fourier inversion the untruncated coefficient is
$$
 \frac{\sqrt7}a\sum_{d\ge3,\ d\ {\rm odd}}\frac{\Lambda(d)}{\sqrt d}
 [D_j(d;1)-D_j(d^{-1};1)]
 [K_j(\ln(d/7))-K_j(\ln(7d))].
$$
The inverse is modulo $2^j$. The second kernel vanishes. The first requires $7/e\le d\le7e$. In that interval the class $7\bmod32$ supplies only seven, and $23\bmod32$, the inverse class, supplies nothing. Hence the full coefficient is **exactly** $D_j(7;1)$. This is the seed-specific step.

For completeness the normalization factor is below 4 by integrating on $[-1,1]$ and using $P_j(t)\ge1-1/(12j)$ there. For $|u|\le1/2$, $|t|\ge T_j$,
$$
 |H_j(t+iu)|\le24(3j/|t|)^{2j}.
$$
Use $|\sin(x+iv)|\le e^{|v|}$. The [logarithmic derivative bound](odd_trace.md#bounds-at-the-zeros) gives $\sum_\rho(1+(\Im\rho)^2)^{-1}\le2j$ also for $j\ge6$, since $j\ln(2)/2+1/2+2\le j$. Parseval bounds the sum of absolute Fourier coefficients by $2^{j/2}$. Monotonicity of $(1+t^2)t^{-2j}$ gives
$$
 |b_j-D_j(7;1)|\le96j\,2^{j/2}(1+T_j^2)(3j/T_j)^{2j}.
$$
Its $j$th root tends to zero. The error series is entire.

## Dichotomy and remaining step

If seven fails, $B$ is a polynomial plus an entire error. If it survives, the exact coefficients are all signs. Their sequence cannot be eventually periodic. A period $p$ starting at $i$ would make $d_i$ and $d_{i+p}$ equal modulo every power of two by the parity bijection, contradicting strict growth. By [Breuer and Simon, Theorem 5.1](https://web.ma.utexas.edu/mp_arc/c/10/10-29.pdf#page=12) the sign series has a strong natural boundary. Adding an entire function preserves the unbounded radial integrals of the absolute value on every open arc.

Thus **one finite singularity of the germ $B$ would prove survival**. Equivalently, it suffices to show $|b_j|>1/2$ infinitely often. Even a positive limsup for the normalized energy below suffices. Parseval and absolute summability of the error give, as $x\uparrow1$,
$$
 (1-x^2)\int_0^{2\pi}|B(xe^{it})|^2\frac{dt}{2\pi}
 =1-x^{2(\tau-5)}+O(1-x^2)
$$
with the power taken as zero for infinite $\tau$. GRH supplies no lower bound in this calculation. The correlations between the forest coefficients and zero sums remain the issue. The construction is an exact encoding and gives no computational advantage over iteration.

[Verification script](check_conductor_branch.py) compares counts in sibling residues to two independent forest counts for the two possible child heights, tests primitive Fourier support and inversion, checks finite telescoping on both branches, and samples the tail bound. It does not compute the zeros.
