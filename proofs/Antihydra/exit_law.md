# Exact avoidance, a shifted beta law and a random series for Antihydra

This is an elementary reduction, inspired by the infinite product viewpoint of the [OpenAI Bernoulli convolution preprint](https://github.com/openai/math/blob/main/preprints/Arithmetic-classification-and-non-Pisot-singularity-for-Bernoulli-convolutions-October-3-2026/README.md). The integer-valued noise constructed below has infinite support. I do not apply a two-digit classification theorem to it. No proof of the final one-sided bound or claim of priority is intended.

## A probability test without the unknown real phase

Write $\beta=3/2$, $a=2/3$, $b=\ln\beta$. For $0<y<1$ put $z_i=\beta^i(7+y)$ and let $r_i$ be the centered representative of $z_i$ modulo 2 in $[-1,1)$. Work on the set $D_n$ where all $|r_i|<a$ for $0\le i<n$. This is the exact distance condition at odd integers, up to endpoints. Set
$$
 R(u)=\frac{1-\beta u}{1-u}\quad (0\le u<a),\quad
 U=y\prod_{r_i<0}R(|r_i|),\qquad V=(1-y)\prod_{r_i\ge0}R(|r_i|),
$$
using only $0\le i<n$. Take the following probability density with respect to $dy$, zero off $D_n$:
$$
 p_n(y)=12012\,\beta^{7n}(UV)^6.
$$
For $n=3k+1$, define $P_n=\Pr_{p_n}(V<\beta^k U)$.

**Exact gap.** Let $d_0=7$, $d_{i+1}=\lceil\beta d_i\rceil$, $w_i=d_i\bmod 2$, $E_n=\sum_{i<n}w_i$. Then
$$
 \begin{aligned}
 3E_n\ge n&\quad\Longrightarrow\quad P_n\ge .7711560474624,\\
 3E_n<n&\quad\Longrightarrow\quad P_n\le .2288439525376.
 \end{aligned} \tag{1}
$$
Thus $P_n>1/2$ for every candidate horizon is equivalent to survival. This test rejects all phases leaving the exact sectors in the [nearby-phase counterexample](harmonic_tree.md) as soon as they leave. It no longer requires evaluating a harmonic sum at the unknown phase $K$. [The boundary calculation](exit_guard.md) gives an explicit tolerance for moving the sectors. The density has exponentially narrow support, so naive sampling from a uniform phase is inefficient.

## Proof by two telescoping products

Inside $D_n$ write $z_i=d_i+q_i$. At an even integer part the condition is $0<q_i<2/3$, giving $q_{i+1}=\beta q_i$. At an odd integer part it is $1/3<q_i<1$, giving $1-q_{i+1}=\beta(1-q_i)$. The integer part advances by the stated recurrence, and each permitted interval maps onto the full next unit cell. Thus the terminal coordinate $t=q_n$ runs over $(0,1)$, with $y=a^n(d_n+t)-7$. Endpoints have zero measure. The branch factors are
$$
 R(|r_i|)=
 \begin{cases}
 (1-q_{i+1})/(1-q_i),& w_i=0,\\
 q_{i+1}/q_i,&w_i=1.
 \end{cases}
$$
The complementary coordinate changes by the constant factor $\beta$ on each of these branches. Multiplying gives
$$
 \boxed{U=a^{n-E_n}t,\qquad V=a^{E_n}(1-t).} \tag{2}
$$
In particular $p_n(y)dy=12012t^6(1-t)^6dt$, a beta distribution with parameters 7 and 7. Its distribution function is
$$
 B(u)=\sum_{j=7}^{13}\binom{13}{j}u^j(1-u)^{13-j},
$$
by differentiation. Hence
$$
 \ln(V/U)=b(n-2E_n)+\ln((1-t)/t).
$$
The random term has the same symmetric law at every horizon. If $3E_n\ge n$ then $n-2E_n\le k-1$, and $t>2/5$ suffices. If $3E_n<n$ then $n-2E_n\ge k+1$, and $t>3/5$ is necessary. Evaluating $B(3/5)=1-B(2/5)$ gives (1).

**An integral test with integer powers alone.** Put $J_n=\int_{D_n}U^5V^7\,dy$. By (2),
$$
 J_n=\frac{5!7!}{13!}\beta^{-7n+n-2E_n}.
$$
Survival at $n=3k+1$ is equivalent to $J_n<(5!7!/13!)\beta^{-7n+k}$. The two possible sides are separated by a factor at least $\beta^2$. The dependence on $n$ here is essential.

## Exact embedding into an integer-valued random series

For real $|\tau|\le10^{-4}$ define the 2-periodic function
$$
 M_\tau(x)=
 \begin{cases}
 R(|r|)^{6+i\tau\operatorname{sgn}r}, & |r|<2/3,\\
 0,&\text{otherwise},
 \end{cases}
$$
with $r$ the centered representative of $x$ modulo 2, and value 1 at zero. The powers use the real logarithm. There is a probability distribution on **all integers** with characteristic function $\mathbb E\exp(\pi i x X)=M_\tau(x)$. A proof of positivity is below.

For independent draws $X_j$ the convergent random series $Z=\sum_{j\ge1} a^j X_j$ has the explicit transform
$$
 \mathbb E\exp(\pi i x Z)=
 \begin{cases}
 (1-|x|)^{6+i\tau\operatorname{sgn} x},& |x|<1,\\
 0,& |x|\ge1.
 \end{cases} \tag{3}
$$
Indeed the single-step probabilities are $O((1+|m|)^{-2})$. Thus $\sum_j\mathbb E|a^j X_j|^{1/2}$ converges, giving absolute convergence almost surely. For $|x|<1$ the product telescopes by $R(a^j|x|)=(1-a^{j-1}|x|)/(1-a^j|x|)$. For $|x|\ge1$ some $a^j|x|$ with $j\ge1$ belongs to $[a,1]$.

The information about seven occurs in the **finite** product. Define
$$
 I_n(\tau)=\int_0^1 y^{6-i\tau}(1-y)^{6+i\tau}
 \mathbb E\exp\left(\pi i(7+y)\sum_{j=0}^{n-1}\beta^j X_j\right)dy .
$$
Let $I_0$ use the empty sum. The expectation multiplies out to $\prod_{j<n}M_\tau(z_j)$. Using (2) yields
$$
 D_n(\tau):=\frac{\beta^{7n} I_n(\tau)}{I_0(\tau)}
 =\exp(i\tau b(n-2E_n)). \tag{4}
$$
Here $I_0(\tau)=\Gamma(7-i\tau)\Gamma(7+i\tau)/13!$ is positive. For $n\ge10^6$ choose $\tau=\pi/(2bn)<10^{-4}$. The angle in (4) lies in $[-\pi/2,\pi/2]$, so **survival is equivalent to $\Im D_n(\tau)\le1/2$**. A modulus bound cannot give this, since $|D_n(\tau)|=1$ for both outcomes. Likewise (3) by itself loses all information about the seed in this frequency range.

For complex $|\Im\tau|<6$ use the product formula for the integral, with no probability interpretation required. Equation (2) gives (4) directly there. In particular the critical weights proposed in the discussion are recovered exactly:
$$
 (4/3)^{n-E_n}(2/3)^{E_n}
 =\left(\frac4{3\sqrt2}\right)^n D_n\left(-\frac{i\ln2}{2b}\right).
$$
The threshold is $(32/27)^{n/3}$ as before.

## Why the Fourier coefficients really are probabilities

On $0\le u\le a$ put $g_z(u)=R(u)^z$ with $z=6+i\tau$ and endpoint value zero. The coefficient for $m\in\mathbb Z$ is $c_m=\Re\int_0^a g_z(u)\exp(-\pi i m u)du$ by conjugate reflection. For $m\ne0$ two integrations by parts give
$$
 (\pi m)^2 c_m=3-\Re\int_0^a g_z''(u)e^{-\pi i m u}du .
$$
At $\tau=0$,
$$
 g_6''(u)=3\frac{R(u)^4}{(1-u)^4}\left(\frac52-2(1-\beta u)\right)\ge0,
 \qquad \int_0^a g_6''=3.
$$
On $[0,1/4]$ this is at least $1.5(5/8)^4>.22$. The integral of $1-\cos(\pi m u)$ on that interval is above $.024$ for $|m|=1$ by the exact sine value, and for $|m|\ge2$ by $1/4-1/(2\pi)$. The untwisted coefficient times $(\pi m)^2$ is therefore greater than $.22\cdot.024$.

Now $|z(z-1)-30|\le12|\tau|$, $|R^{i\tau}-1|\le |\tau|\cdot|\ln R|$, $|R'|\le9/2$, $|R''/R'|\le6$. Expand $g_z''=z(z-1)R^{z-2}(R')^2+zR^{z-1}R''$, subtract at $z=6$ and integrate with $v=R(u)$. This gives
$$
 \|g_z''-g_6''\|_1\le |\tau|\left[\tfrac92(12/5+30/25)+6(1/6+6/36)\right]<20|\tau|
$$
for nonzero $\tau$. Thus every nonzero Fourier mode stays positive and has size $O(m^{-2})$. At $m=0$ the untwisted integral is at least $(5/8)^6/4$, and the change is bounded by $|\tau|\int_0^a R^6|\ln R|du\le |\tau|$. Absolute convergence and continuity give $\sum c_m=M_\tau(0)=1$.

## Checks and remaining problem

[The rational verifier](check_exit_law.py) checks 6,138 interior points covering every binary word through length ten, the density Jacobian, the coefficient inequalities, and the two test seeds at length four. The probabilities for 7 and 21 are approximately $.985106$ and $.228844$ respectively. Individual draws can give either verdict. Only the distributional comparison in (1) is exact.

The missing estimate is an upper bound on $J_n$, or equivalently a lower bound on $P_n$, at the specified seed over all remaining candidate horizons. The exact transform (3) illustrates why a theorem only about the infinite convolution would be insufficient. The finite product retains a direction that disappears in the infinite limit.
