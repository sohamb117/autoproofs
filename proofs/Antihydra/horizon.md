# A two-window entropy bound for late Antihydra failures

Research draft for independent checking. I build on the two-block decomposition of [Yi Yu, *Antihydra (Beaver Math Olympiad, Problem 2): A Longer Finite-Window Survival Bound*, §4, pp. 3–5](https://zenodo.org/records/24803825/files/ext_other_beavermatholympiad_beaver_math_olympiad_pro_ca77d6.pdf?download=1) ([abstract](https://aixiv.online/abs/2612.02187)). The cited preprint gives a horizon constant of approximately 1.95379012. Here a different collision estimate, ternary Shannon entropy, and two overlapping future windows give 2.30. This is a statement about counts of seeds. It does not decide the seed 8.

## Statement

Put $H(x)=\lfloor3x/2\rfloor$, $m=\lfloor\log_2 X\rfloor$. A prefix of length $n$ fails if fewer than $n/3$ of $x,H(x),\ldots,H^{n-1}(x)$ are even. For sufficiently large $X$,
$$
 \#\{1\le x\le X:\text{some prefix fails at a length in }[m,\lfloor 2.30m\rfloor]\}
 \le X^{1-10^{-20}}. \tag{1}
$$
The set in (1) even allows earlier failures. The quantifier concerns the balance at a length in the displayed interval, with the integer orbit continued regardless of earlier balance. The classical Subspace Theorem suffices for this asymptotic statement. With [Theorem A of the reported effective abc result](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L128-L137), one can compute a threshold directly. I have not audited that manuscript. Its tower bound is impractical.

All logs and entropies below are in bits. Let $b=\log_2 3$, $a=1/b$, $\theta=1-a$, and $h_2$ denote binary entropy. We use $\mathcal H$ for Shannon entropy.

## 1. Two blocks and a collision lemma

Set $D_s(e)=\sum_{i<s}2^i3^{s-1-i}e_i$ for the parity bits $e_i=H^i(x)\bmod 2$. Then $3^s x=2^s H^s(x)+D_s(e)$ and $0\le D_s<3^s$. The first differing bit of two words gives the exact valuation at 2 of the difference of their $D_s$ values. Thus parity words biject with seed residues modulo $2^s$.

Use either $r=\lfloor bm/2\rfloor$ or $r=\lfloor1.30m\rfloor$, and set
$$
 k=\lfloor r/b\rfloor,\quad \ell=\min(k,m-k)-\lceil 10^{-5}m\rceil,
 \quad N=3^k,\quad P=2^{m+r},\quad M=2^{r+\ell}.
$$
The three consecutive parts of the past word have lengths $k,m-k-\ell,\ell$. Write $U$ for the middle word. Let $Y=H^m(x)\bmod 2^r$. As in Yu, the congruence
$$
 x\equiv3^{-m}(D_m+2^mY)\pmod P
$$
gives a sum on the unit circle after division by $P$. The first block contributes $A/N+D_k/(NP)$ with $A=-P^{-1}D_k\bmod N$. The last block contributes $V=(3^{-m}D_\ell\bmod M)/M$. Here each $D$ for an individual block uses its own local indices. Put $J=\lfloor NV\rfloor$. Given $U,Y$, the value $Z=A+J\bmod N$ has at most 8 possibilities. Indeed $x/P\in[0,2/2^r]$, and the two rounding errors sum to at most $1/P+1/N$. Since $N\le2^r$, the compatible grid points lie on an arc of length at most $4/N$.

**Claim.** For all sufficiently large $m$, no two last words give the same $J$.

If they do, put $u=\Delta D_\ell$ and $v=\Delta(3^{-m}D_\ell\bmod M)$ using ordinary representatives. Both are nonzero, since $3^\ell<M$, and
$$
 0<|u|<3^\ell,\quad 0<|v|\le 3\cdot 2^\ell,\quad
 3^m v-u=2^{r+\ell}w.
$$
The bound on $v$ follows from $M/N<3\cdot 2^\ell$. Also $w\ne0$ and $|w|\le2\cdot3^m|v|/2^{r+\ell}$.

For the effective proof, divide this signed relation by $g=\gcd(3^m v,u)$ and arrange it as a coprime positive abc triple with largest term $C$. Then $3^m|v|/g\le C\le 2\cdot3^m|v|/g$ and the radical $R$ is at most $6|uvw|/g$. This uses $g\mid u$ and bounds the primes in the other reduced terms by those of $6vw$. Consequently
$$
 R/C\le 12|uv|/2^{r+\ell}\le36\cdot2^{b\ell-r}\le36\cdot 2^{-b10^{-5}m}.
$$
But $\log C\le3m$ and $\log C\ge b(m-\ell)$ for large $m$. Effective abc with $\epsilon=10^{-6}$ gives a contradiction as soon as the height passes its explicit exceptional bound and $36\cdot2^{-(b10^{-5}-3\epsilon)m}<1$.

Alternatively apply the [quantitative Subspace Theorem, Evertse–Ferretti, §3](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=12) in its classical qualitative form. Use the vector $(3^m v,u)$ and the two coordinate forms at infinity and 3, and $X-Y,Y$ at 2. The product of the six absolute values is at most $|uv|2^{-r-\ell}\le3\cdot 2^{-b10^{-5}m}$. Passing to the primitive vector can only decrease this product by the product formula. Its height is at most $2^{3m}$. Thus all sufficiently large examples lie on finitely many rational lines. Yet their nonzero slopes have absolute value at most $3^{\ell-m}\to0$. This proves the claim without a threshold from that argument.

## 2. A ternary entropy inequality

For a distribution $p$ on three symbols and an independent uniform bit supported on any two distinct ternary residues, the entropy of their sum modulo 3 is at least
$$
 1+\theta\mathcal H(p). \tag{2}
$$
The output probabilities are a permutation of $(1-p_i)/2$. With natural logs for this calculus argument set $c=2\theta$ and $g(x)=-(1-x)\ln(1-x)+cx\ln x$. We need $\sum g(p_i)\ge0$. On the boundary the sum is $(1-c)$ times a nonnegative binary entropy in nats. At an interior minimum the derivatives agree. As $g''(x)=c/x-1/(1-x)$ changes sign once, there are at most two distinct coordinates, and two on the strictly concave branch cannot give a minimum. Apart from the uniform point, one need only consider $(z,z,1-2z)$ with $0<z<1/3$. The derivative of the sum divided by two is
$$
 \ln((t+1)/2)-c\ln t,\qquad t=(1-2z)/z.
$$
For $t>1$ this first decreases from zero and then increases to infinity because $1/2<c<1$. Thus as $z$ increases the only interior turning point is a maximum. The endpoints give zero, proving (2).

## 3. Entropy after conditioning on a large seed set

Choose $x$ uniformly in any set $S\subset[1,X]$ of size at least $2^{(1-\delta)m}$, $\delta=2\cdot10^{-20}$. The past word has entropy at least $m-d$, $d=\delta m+1$, since each word admits at most two seeds. The map from the first block to $A$ is triangular in reverse bit order, revealing one bit per ternary digit from least significant to most significant. Indeed the reversed weights have successive valuations $0,1,\ldots,k-1$ at 3, and multiplication by $-P^{-1}$ is a 3-adic unit. The last block maps injectively to $J$ by the claim. Hence
$$
 \mathcal H(A\mid J,U)\ge k-d,\qquad
 \mathcal H(J\mid U)\ge\ell-d.
$$

Let $A_i,J_i,Z_i$ be ternary digits, starting with the least significant, and let $C_i=(U,A_{<i},J_{<i})$. The incoming carry is determined by $C_i$. Conditionally on $C_i,J_i$, the bit determining $A_i$ can be replaced by a fair independent bit. The sum over $i$ of the mean relative entropies in bits of these bit laws from the fair one is at most $d$, since $\sum_i\mathcal H(A_i\mid C_i,J_i)\ge\mathcal H(A\mid U,J)$. By Pinsker and Jensen the average total variation cost is at most $v=\sqrt{(\ln2)d/(2k)}$. The ternary entropy error averaged over digits and histories is at most $h_2(v)+v$ for large $m$. This follows by coupling with mismatch probability equal to total variation and bounding the extra information by the mismatch bit plus one bit on mismatch. Each variation here is at most $1/2$.

Since $C_i$ determines $Z_{<i}$, applying (2) after replacement gives
$$
 \mathcal H(Z\mid U)\ge k+\theta\sum_i\mathcal H(J_i\mid C_i)-k(h_2(v)+v).
$$
The sum is at least $\ell-2d$. Indeed it is $\mathcal H(J\mid U)$ less the sum of $I(J_i;A_{<i}\mid U,J_{<i})$, and this loss is at most $I(J;A\mid U)\le d$. Using the 8-point bound and the parity bijection for the future, we obtain
$$
 \mathcal H(\text{next }r\text{ parity bits})=\mathcal H(Y)
 \ge k+\theta(\ell-2d)-k(h_2(v)+v)-3. \tag{3}
$$
This argument permits dependence between the past blocks. Replacing both by independent uniform words after conditioning on a late failure would not be valid.

## 4. Two windows force the balance

Let $A'$ denote the first $m$ parity bits, $B$ the following $s=\lfloor bm/2\rfloor$ bits, and $C$ the remaining $t=\lfloor1.30m\rfloor-s$ bits. Write $E$ for the expected number of even terms with the indicated subscripts. Use $p=0.28621$, $q=0.07883$. For sufficiently large $m$, (3) gives
$$
 \mathcal H(B)\ge s h_2(p),\qquad
 \mathcal H(BC)\ge s h_2(p)+t h_2(q).
$$
Indeed the slopes of $k+\theta\min(k,m-k)$ as a function of $r$ are $a(2-a)$ then $a^2$, changing at $bm/2$. These exceed $h_2(p)$ and $h_2(q)$ by more than $0.000012$ and $0.000029$, respectively. The loss $\theta\lceil10^{-5}m\rceil$ costs less than $0.0000037m+1$. The other losses in (3) and rounding together cost less than $10^{-6}m$ for $m\ge10^{20}$. Also $E_{A'}\ge0.499999m$ by $\mathcal H(A')\ge m-d$ and the binary entropy bound.

Suppose $S$ consists of seeds failing at a common length $m+r$. For $r\le0.49m$, $E_{A'}$ alone contradicts failure. For $0.49m<r\le s$, the first $r$ bits of $B$ have entropy at least $r-s(1-h_2(p))>r h_2(0.2)$, so contain at least $0.2r$ expected evens. Again $0.499999m+0.2r>(m+r)/3$.

For $r=s+u$ with $0\le u\le t$, write $C_u$ for the first $u$ bits of $C$. Concavity of binary entropy gives $E_B\ge sp$ and
$$
 \mathcal H(BC_u)\le s h_2(p)+h_2'(p)(E_B-sp)
             +u h_2(q)+h_2'(q)(E_{C_u}-uq).
$$
Use $\mathcal H(BC_u)\ge\mathcal H(BC)-(t-u)$ and $0<h_2'(p)<h_2'(q)$ to deduce
$$
 E_B+E_{C_u}\ge sp+tq-(t-u)
 \left(q+\frac{1-h_2(q)}{h_2'(q)}\right).
$$
The parenthesis is below $0.249<1/3$. Thus the weakest balance margin is at $u=t$, where
$$
 0.499999+(b/2)p+(1.30-b/2)q-2.30/3>0.00015.
$$
Floors cost only a constant. This contradicts failure at every such common length. There are $O(m)$ possible lengths. The union bound gives $O(m2^{(1-\delta)m})\le X^{1-10^{-20}}$ for sufficiently large $m$, proving (1).

## Consequence and limitation

As in Yu, within a fixed dyadic residue class that survives its prescribed prefix and ends it at balance $u$, the limiting fraction surviving to $\lfloor2.30m\rfloor$ is $1-((\sqrt5-1)/2)^{1+u}$. This follows from fair independent parity bits at every fixed depth, the geometric binomial tail for failures up to $m$ (each length-$j$ prefix occurs at most $X/2^j+1$ times), and (1) thereafter. The fair walk extinction probability from height 1 is the least nonnegative solution of $z=(1+z^3)/2$ by the ternary-tree recursion. A class that already failed has survival fraction zero.

A fixed seed is too small a set for the entropy premise. In particular no inference that 8 survives forever follows from (1). The estimates leave an exceptional set growing with $X$.

## 5. Shrinking dyadic neighborhoods of the target, and a GRH application

A refinement is useful because a global exceptional-set bound may say nothing in a progression. Fix any $0\le L\le m/10000$ and prescribe the first $L$ bits, equivalently one residue class of $x$ modulo $2^L$. In **each such class**, the number in (1) is at most
$$
 2^{m-L-10^{-20}m}
$$
for all sufficiently large $m$, uniformly in the prescribed word. This permits $L$ substantially larger than the saving exponent in (1).

To prove it, start with a set of size at least $2^{m-L-\delta m}$. Only $m-L$ past bits remain free. Both choices of $k$ exceed $L$. In the triangular ternary encoding of $A$ the fixed bits occur last, so the first $k-L$ trits of $A$ have conditional entropy at least $k-L-d$ given $J,U$. The last $L$ trits are determined by earlier trits and the fixed prefix. Thus $I(J;A\mid U)\le d$ still holds, and $\mathcal H(J\mid U)\ge\ell-d$. At a deterministic trit the conditional output entropy is exactly $\mathcal H(J_i\mid C_i)$, at least $\theta$ times that entropy. Equation (3) therefore loses only $L$, with the variation parameter now computed using $k-L$ in place of $k$. The same numerical error estimates hold since $k-L>0.49m$.

This gives $E_{A'}\ge0.499999(m-L)$ ignoring the prescribed bits. The short-window argument still works since $1-(s(1-h_2(p))+L)/(0.49m)>h_2(0.2)$. For the long window, the tangent bound gives $E_B\ge sp-L/h_2'(p)$. Applying the two tangents together and using the loss $L$ in the joint entropy bound gives
$$
 E_B+E_{C_u}\ge sp+tq-(t-u)\left(q+\frac{1-h_2(q)}{h_2'(q)}\right)-\frac L{h_2'(p)}.
$$
In particular the total loss relative to the unconditioned argument is at most $(0.499999+1/h_2'(p))L<0.000126m$. This leaves a positive margin. The union over lengths is absorbed as before.

Now take $X=2^m$, $L\ge1$, and an odd class $d\equiv d_0\pmod{2^L}$. Use shifted prime seeds $x=d+1$ for primes $d<2^m$. Under [Dirichlet GRH](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean), if $x\equiv d_0+1$ has survived the prescribed $L$ steps with balance $u$, the proportion of these primes whose seed survives through $\lfloor2.30m\rfloor$ is
$$
 1-\rho^{1+u}+O(2^{-10^{-21}m}),\qquad \rho=(\sqrt5-1)/2. \tag{4}
$$
If the prescribed prefix has failed the proportion is zero. The case $d_0=7$ tests a shrinking 2-adic neighborhood of the exact shifted seed.

Indeed for $j=\lfloor m/4\rfloor$ the [GRH character-sum estimate](https://wrap.warwick.ac.uk/id/eprint/92816/1/WRAP-orderings-weakly-correlated-random-variables-contestants-Harper-2017.pdf#page=8) and partial summation give $\operatorname{Li}(2^m)/\phi(2^j)+O(m^2 2^{m/2})$ primes per odd class. Summing errors over at most $2^{j-L}$ classes and dividing by the prime count in the original class costs $O(m^3 2^{-m/4})$. Thus up to time $j$ the free bits have fair-walk probabilities with that much total error. The probability of first failure later in the fair walk is at most $\sum_{v>j-L}2^{-v(1-h_2(1/3))}$ since the free portion must have fewer than $v/3$ even terms. From $j$ to $m$ the integer count gives the same bound up to a factor $O(m)$ after division by the prime count. From $m$ through the final horizon use the class estimate above, losing only another factor $O(m)$. This proves (4).

This gives a direct joint use of the two reported results. Effective abc supplies the computable separation threshold in the last-block step. GRH gives the short-prefix law for prime inputs in shrinking classes. Even for $d_0=7$ this still conditions on survival of the prescribed prefix. It does not show that the individual prime 7 avoids the exceptional set in the subsequent window.
