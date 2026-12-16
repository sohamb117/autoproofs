# A directed product test for Antihydra and an obstruction to uniform decay

Research draft. I use the product viewpoint from the [OpenAI Bernoulli convolution preprint](https://github.com/openai/math/blob/main/preprints/Arithmetic-classification-and-non-Pisot-singularity-for-Bernoulli-convolutions-October-3-2026/paper.pdf). The estimates below are separate arguments. They do not assume that classification, GRH or abc. I have not checked priority.

## A sufficient bound with the exact one-third threshold

Write $\beta=3/2$, $a=1/\beta$, $x_0=8$, $x_{i+1}=\lfloor\beta x_i\rfloor$, $d_i=x_i-1$, $w_i=d_i\bmod 2$, $E(N)=\sum_{i<N}w_i$. Thus $w_i=1$ counts even inputs. From $2d_{i+1}=3d_i+w_i$,
$$
 K=\lim a^i d_i,\quad K\beta^i=d_i+f_i,\quad
 f_i=\tfrac13\sum_{h\ge0}a^h w_{i+h}.
$$
Both digits recur since a constant tail would force $x_i$ or $d_i$ divisible by arbitrarily high powers of 2. Thus $0<f_i<1$. Put $y_*=K/2$. The key identity is
$$
 \{y_*\beta^i\}=(w_i+f_i)/2=w_i+f_{i+1}-f_i.
$$
In particular all the phases lie in the outer thirds. For $A\ge1$ define
$$
 g_A(u)=\min(\{u\},A(1-\{u\})),\quad
 S_N(y)=\sum_{i<N}g_A(y\beta^i),\quad
 F_A(z)=\prod_{h\ge0}\exp(-g_A(a^h z)).
$$
The last product converges to a positive value for fixed real $z$ by the Lipschitz bound. It is a directed product, generally asymmetric, so it should not be identified with the modulus of the Fourier transform of a probability measure.

At first failure $3E(N)-N=-1$ by the [machine reduction](https://wiki.bbchallenge.org/wiki/Antihydra). The first three inputs 8, 12, 18 are even, so $f_0>19/27$. Therefore
$$
 S_N(y_*)\le E(N)+f_N-f_0<N/3-1/27.
$$
It suffices to prove, for $A=8$ and every $N>10^6$ congruent to 1 modulo 3,
$$
 \frac{F_A(y_*\beta^{N-1})}{F_A(a y_*)}=e^{-S_N(y_*)}\le e^{-N/3}.
 \tag{1}
$$
This is open. [Integer interval checks](check_fourier.py) verify the stronger strict inequality through one million at every candidate length. The script propagates a tail interval $[0,1]$ backwards with outward rounding. At each term it takes the smaller of the two lower bounds for the linear pieces. For lengths from 1000 onward in this check, the smallest certified mean exceeds 0.44478.

## Why a uniform estimate cannot work

In **every** open interval $I\subset(0,\infty)$, at arbitrarily large $N\equiv1\pmod3$, there are $y\in I$ with
$$
 S_N(y)/N\le \frac{A}{2(A+1)}\frac{\ln 2}{\ln 3}+o(1).
 \tag{2}
$$
For $A=8$ this is about 0.2804. Even as $A$ increases the right side stays below 0.316 in the limit. In fact a dense countable intersection of open sets of fixed frequencies has liminf at most the constant in (2), by applying continuity and the Baire category theorem to the unions of strict sublevel sets over arbitrarily late candidate lengths, with slack $1/r$ for each integer $r\ge1$. This is a statement about topology, with no claim about Lebesgue measure.

**Proof.** Shrink $I$ to a bounded interval away from zero of multiplicative width less than $\beta$. Choose a nonnegative smooth periodic function $W$ of period one with mean 1 supported modulo one inside $\log_\beta I$. For an integer $L$ tending to infinity, put $M=\lfloor e^{\sqrt L}\rfloor$ and use weights
$$
 b_m=m^{-1}W(\log_\beta(m2^L)),\qquad 1\le m\le M.
$$
We need the following uniform estimate, with $\mu=A/(2(A+1))$,
$$
 \sum b_m=\ln M+O_W(1),\qquad
 \sum b_m g_A(mu)\le\mu\ln M+O_{W,A}(1)\quad(u\in\mathbb R).
$$
Indeed write $e(v)=\exp(2\pi i v)$. Uniformly in $v$, for $D=\min(M,\lfloor1/\|v\|\rfloor)$ with $D=M$ at integers, one has
$$
 \sum_{m\le M} b_m e(mv)=\ln D+O_W(1).
$$
Up to $D$ replace the phase by 1 at total cost $O_W(D\|v\|)$. Replace the sum by an integral with bounded error since the derivative of the weight is $O_W(m^{-2})$. Integration in $\ln m$ gives the stated main term by periodicity. Beyond $D$ use summation by parts and the geometric sum bound $O(1/\|v\|)$. The Fourier series of the tent has mean $\mu$ and absolutely summable coefficients
$$
 \widehat g_A(k)=\frac{A+1}{4\pi^2k^2}\left(e(-kA/(A+1))-1\right)\quad(k\ne0).
$$
Their real parts are nonpositive. Thus every real main term $\ln D$ contributes nonpositively after pairing opposite frequencies. This proves the estimate.

For each positive weight take the unique integer $j$ with $y=m2^L\beta^{-j}\in I$. Uniformly $j=J+O_I(\sqrt L)$ where $J=\lfloor L\log_\beta 2\rfloor$. The first $j$ terms in reverse order cost $g_A(m2^L a^r)$ for $1\le r\le j$. Replacing $j$ by $J$ costs $O_I(\sqrt L)$. Average over $m$ by the estimate just proved for each $r$. Some $m$ has cost at most $\mu J+O_{I,W,A}(\sqrt L)$. At indices $j$ through $j+L$ inclusive all phases are integers. Choose the largest $N\le j+L+1$ congruent to 1 modulo 3. Taking $J/(J+L)\to\ln 2/\ln 3$ proves (2).

Every fixed initial sequence of outer-third choices for $y_*$ persists on a small open interval about it. The constructed frequencies can therefore imitate any **finite** such sequence. They need not satisfy the infinite coding constraint for seed 8.

## A uniform bound that does hold

Let $c_0=1/(\ln(1.732)\ln(4\cdot9^9/8^8))$. Uniformly for $1\le y\le 3/2$,
$$
 \#\{0\le i<N:\|y\beta^i\|\ge1/5\}\ge(c_0/2-o(1))\ln N\ln\ln N.
 \tag{3}
$$
Here $\|\cdot\|$ denotes distance to an integer. Round $y\beta^i$ to a nearest integer $k_i$ and set $s_i=2k_{i+1}-3k_i$. Then $|s_i|\le 5/2$, so nonzero errors are $\pm1,\pm2$. Each forces one of its endpoints to have distance at least $1/5$.

Apply the [scale proof](distance.md) based on [Evertse and Ferretti, Theorem 1.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4) to the identity
$$
 3k_t+\sum_{r<T}s_{t+r}a^r=3a^T k_{t+T}.
$$
Here are all changes. Use $t\ge3$, so $3k_t>6$ dominates the sum of the absolute powers. Among powers alone the largest exponent has uniquely smallest 3-adic valuation. No nonempty subsum vanishes. The all-zero case forces $2^T\mid k_t$, impossible when $3k_t\le 2^{0.8T}$. For dimension $n$ add $1/(2000n)$ to each noninitial infinity entry of the table when $T\ge2000n$. This covers the factor 2, leaves the column maxima unchanged and gives $S\le-0.2+(\log_2 3)/8+1/2000<-4/3200$. At 2 the bound only improves. The smaller lengths add $O(\ln(n+1))$ scales for each dimension. All starting heights satisfy the block condition eventually uniformly since $k_t\le(3/2)^{t+1}+1$. The same scale count therefore gives at least $(c_0-o(1))\ln N\ln\ln N$ errors through index $N-2$. Each endpoint is charged at most twice, proving (3).

Since $g_A(u)\ge\|u\|$, (3) implies $S_N(y)\ge(c_0/10-o(1))\ln N\ln\ln N$ and applies to $y_*$ by a fixed shift of indices. It also gives a consequence for an ordinary Bernoulli convolution. For the law $\nu$ of $\sum_{h\ge0} a^h B_h$ with independent fair zero-one digits,
$$
 |\widehat\nu(\xi)|=\prod_{h\ge0}|\cos(\pi a^h\xi)|
 \le\exp\left[-(c-o(1))\ln\ln|\xi|\,\ln\ln\ln|\xi|\right],
 \qquad c=-\tfrac12 c_0\ln\cos(\pi/5)>0.0426.
$$
Indeed normalize $|\xi|=y\beta^{N-1}$ and keep the first $N$ factors. This beats any fixed inverse power of the logarithm. It supplies no polynomial decay in frequency. Even a polynomial bound for the ordinary symmetric product would require a further argument to control the directed product at the specific exponent in (1).
