# Antihydra as a correlation with primitive Dirichlet characters

This reduction retains the one-third threshold. The unanswered step is a pointwise correlation inequality at the identity of the group of odd residues. The mean-square bound below is conditional on Dirichlet GRH, as included in [OpenAI's reported formalization](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). I have not audited that proof. No novelty claim is intended.

## A product with an exact integral on each cell

Use $d=x-1$, $T(d)=\lceil 3d/2\rceil$. Write $E_n(d)$ for the number of odd values among the first $n$ terms starting at $d$, including $d$ itself. These are the even terms of the original orbit. The target is $3E_n(7)\ge n$. Define
$$
 W_n(d)=(8/7)^{n-E_n(d)}(6/7)^{E_n(d)},\quad
 G=(384/343)^{1/3},\quad R=\sqrt{50/49}.
$$
Thus $W_n(7)>G^n$ iff the target fails at $n$. The weights have mean one on each fresh parity bit and $R$ is their root mean square. The choice $6/8$ approximates the ratio $1/\sqrt2$ maximizing $G/R$ among two weights with mean one.

Inspired by the positive trigonometric products used for [Bernoulli convolutions, the non-Pisot example](https://github.com/openai/math/blob/main/preprints/Arithmetic-classification-and-non-Pisot-singularity-for-Bernoulli-convolutions-October-3-2026/build/nonpisot.tex), use a periodic step function $P$ of period two, with values $12/7,0,9/7$ on the three successive half-open intervals of length $2/3$ in $[0,2)$. This adaptation is a product of step functions. Its Fourier series has no nonconstant frequencies divisible by three, by integration over the three intervals. No assertion from that paper about absolute continuity at $2/3$ is required.
$$
 \int_d^{d+1}\prod_{i=0}^{n-1}P((3/2)^i y)\,dy=W_n(d).
$$
Indeed, on a cell with even integer part only its first two thirds survive the first factor. On an odd cell only the last two thirds survive. In either case dilation by $3/2$ takes the surviving interval bijectively onto $[T(d),T(d)+1)$. The Jacobian gives exactly the indicated weights. The product's mean on a full period $2^n$ is one. Controlling a particular cell is the hard part.

## An explicit sufficient inequality involving primes

Put $D_j=W_j-W_{j-1}$, with $W_0=1$. Let $n\ge640$, $n\equiv1\pmod3$, $X=2^{\lfloor n/40\rfloor}$ and $m=\lfloor n/8\rfloor$. For odd $b$ put
$$
 S_j(b;X)=\sum_{d<X,\ d\ \mathrm{odd}}\Lambda(d)D_j(bd)
$$
where $\Lambda(p^r)=\log p$ for prime powers and is zero otherwise. All logs are natural. The following **open estimate** suffices for non-halting:
$$
 S_j(1;X)\le e^{n/128}\sqrt X R^j\quad(m<j\le n). \tag{1}
$$
Only the upper side is needed. The signs are explicit, since $D_j(d)=(-1)^{T^{j-1}(d)}W_{j-1}(d)/7$.

**Proof of sufficiency.** A first failure is at $n\equiv1\pmod3$ since the balance goes down by one or up by two. The $d=7$ summand in the positive moment gives
$$
 (\log 7) W_n(7)\le\sum_{d<X,\ d\ \mathrm{odd}}\Lambda(d)W_n(d)
 \le (X/2)\log X\,(8/7)^m+\sum_{j=m+1}^n S_j(1;X).
$$
After division by $G^n$ the right hand side under (1) is at most
$$
 0.009n\exp(-0.0036n)+100\exp(-0.011n)<0.67.
$$
Indeed $\log G-(\log2)/40-\log(8/7)/8>0.0036$ and $\log(G/R)-(\log2)/80-1/128>0.011$. Here there are only $X/2$ odd integers, $\log X<0.018n$ and $\sum_{j\le n}R^j\le R^n/(1-1/R)<100R^n$. Both bounds decrease from $640$ onwards. The earlier prefixes can be checked by direct integer iteration. This argument requires no assumption about the parities of any of the other prime seeds, although (1) itself would constrain them.

## Why primitive characters occur and where GRH enters

Adding $2^{j-1}$ preserves the first $j-1$ parities and changes the next iterate by $3^{j-1}$. Consequently $D_j$ is periodic modulo $2^j$ and changes sign on translation by $2^{j-1}$. On odd residues this translation is multiplication by $1+2^{j-1}$. The character expansion therefore has support only at characters of exact conductor $2^j$. For $q=2^j$ take
$$
 c_j(\chi)=\frac1{\phi(q)}\sum_{r\bmod q,\ r\ \mathrm{odd}}D_j(r)\overline{\chi(r)},\qquad
 \Psi_X(\chi)=\sum_{d<X}\Lambda(d)\chi(d).
$$
Then
$$
 S_j(b;X)=\sum_{\chi\ \mathrm{primitive}\bmod q}c_j(\chi)\chi(b)\Psi_X(\chi),\qquad
 \sum_\chi |c_j(\chi)|^2=\frac{36}{2401} R^{2(j-2)}.
$$
For the norm identity use Parseval, $D_j^2=W_{j-1}^2/49$ and the fact that after the initial odd bit the other bits are independent under uniform odd residues. The parity-flip argument proves this independence inductively.

For each nonprincipal primitive character GRH gives $|\Psi_X(\chi)|\ll\sqrt X\log^2(qX)$ by the [classical explicit formula](https://wrap.warwick.ac.uk/id/eprint/92816/1/WRAP-orderings-weakly-correlated-random-variables-contestants-Harper-2017.pdf#page=8). Orthogonality in $b$ now gives
$$
 \mathbb E_{b\ \mathrm{odd}\bmod q}|S_j(b;X)|^2\ll X n^4 R^{2j}.
$$
Markov's inequality and a union bound show that (1) with $1$ replaced by $b$ holds simultaneously at every required $j$ for all but a proportion $O(n^5 e^{-n/64})$ of odd multipliers modulo $2^n$. In particular for Haar-almost every odd 2-adic multiplier, only finitely many horizons violate the bound.

**Missing estimate.** At $b=1$ all character phases from the multiplier are one. The individual GRH bounds and Cauchy–Schwarz lose a factor of order $2^{j/2}$. The actual missing cancellation is between the explicitly known $c_j(\chi)$ and the prime sums $\Psi_X(\chi)$ across primitive characters. Randomizing $b$ does not prove (1) at $1$. It would also be incorrect to invoke generic orthogonality of the two vectors at that point. In fact replacing 7 with any odd prime below $X$ in the positivity argument works as well, so (1) is stronger than the single-seed question.

The prime range is a choice, not canonical. The projection onto primitive characters removes the principal term and all smaller conductors. This gives a test for a proposed new character-sum estimate. It does not make the original problem a consequence of GRH alone.

## Diagnostic checks

Run `python3 validate_shells.py` and `c++ -std=c++17 -O3 shells.cpp -o /tmp/ah-shells && /tmp/ah-shells 22`. The C++ program chooses the first candidate horizon at or above 40 times its argument. It computes all the signed sums directly using odd prime powers and the recurrence modulo diminishing powers of two. The diagnostic is the largest absolute value divided by $\sqrt X R^j$ among $m<j\le n$. The Python check uses full integers and rational weights for the smaller cases, and performs exact checks on cell integrals and the squared norm. The prime sums use floating-point logarithms. For the full scan, run `for k in 16 17 18 19 20 21 22; do /tmp/ah-shells "$k" 880; done`. All 81 candidate horizons from 640 through 880 passed numerically. The largest normalized absolute value was 1.685854 at $X=131072$, $j=123$, well below the minimum allowance $e^5$. This does not establish the general bound. The table gives separate single-horizon runs.

| $n$ | $X$ | Largest normalized magnitude | $j$ |
|---:|---:|---:|---:|
|202|32|1.3090|56|
|322|256|1.2066|44|
|481|4,096|0.7795|68|
|640|65,536|0.9371|123|
|721|262,144|1.1733|128|
|802|1,048,576|1.2246|123|
|880|4,194,304|1.0448|202|
