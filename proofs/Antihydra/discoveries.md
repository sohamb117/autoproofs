# Tracking Antihydra by large prime divisors on the exact orbit

Research draft, without a priority claim. I assume the **Moving binary forms** theorem in [OpenAI's December 11 abc manuscript](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex) for the logarithmic error estimate. I have not audited that manuscript. The finite sufficient test itself is unconditional.

Let $d_0=7$, $2d_{i+1}=3d_i+w_i$, $w_i=d_i\bmod2$, $x_i=d_i+1$. Then $x_0=8$ and $x_{i+1}=\lfloor3x_i/2\rfloor$. Write $E_N=\sum_{i<N}w_i$, so [survival](https://wiki.bbchallenge.org/wiki/Antihydra) requires $3E_N\ge N$ for every prefix. All logarithms below are natural. Put $a=\ln(3/2)$.

## A test of primes exceeding a linear cutoff

Fix $C>0$ and $0<c<\sqrt{2a/\ln 3}=0.85915\ldots$. At step $i$ inspect the last $H_i=\max(1,\lfloor c\sqrt i\rfloor)$ terms through index $i$, truncated at the start. For either sequence $y=d,x$ let $I_i(y)$ be 1 if some prime $p>\max(3,Ci)$ satisfies
$$
 p\mid y_{i+1},\qquad p\nmid\prod_{r=\max(0,i+1-H_i)}^i y_r ,
$$
and 0 otherwise. Let $P_N(y)=\sum_{i<N} I_i(y)$.

**Proposed consequence.** Uniformly in $N$ for each fixed $C,c$,
$$
 0\le E_N-P_N(d),\qquad 0\le N-E_N-P_N(x),\qquad
 N-P_N(d)-P_N(x)=O_{C,c}(\ln(2N)). \tag{1}
$$
In fact the number of missed steps in $[T,2T)$ is bounded independently of $T$. This refers to the individual orbit, without averaging over seeds. The implied constant is not evaluated.

It follows unconditionally that $3P_N(d)\ge N$ for every $N\equiv1\pmod3$ would suffice for non-halting, because first failure has $3E_N=N-1$. Under the moving-form result, replacing $E_N$ by this statistic preserves every subsequential density. It might still lose a close finite decision.

## Which side changes?

Exactly one of the two sequences moves by the factor $3/2$ at each step. If $w_i=0$ it is $d$, and if $w_i=1$ it is $x$. Such a move introduces no prime above 3. The integer on the other side is always
$$
 M_i=\lfloor3d_i/2\rfloor+1.
$$
Thus $I_i(d)\le w_i$ and $I_i(x)\le1-w_i$. The only possible loss occurs when the new $M_i$ has no qualifying prime. These observations give both nonnegativities without abc.

## Controlling primes repeated within the window

Write $\rho(v)$ for the product of distinct prime divisors above 3. If $M_i=d_{i+1}$ then $w_i=1$. For $1\le h\le\min(i+1,H_i)$,
$$
 2^h d_{i+1}-3^h d_{i+1-h}
 =\sum_{r=0}^{h-1}2^r3^{h-1-r} w_{i+1-h+r}.
$$
The right side is strictly between 0 and $3^h$ because its last digit is 1. For $M_i=x_{i+1}$ the same holds after reversing the subtraction and using $1-w$. Hence the product of distinct primes shared with the past window on that side is at most $3^{H_i(H_i+1)/2}$. Put $b=(c^2/2)\ln 3<a$. At a missed step all remaining primes are at most $Ci$ or at most 3. In particular, for **any** set $S$ of $k$ missed steps in $[t,t+u]$,
$$
 \ln\rho\left(\prod_{i\in S} M_i\right)
 \le k b(t+u)+O_c(k\sqrt{t+u}+k)+\vartheta(C(t+u)), \tag{2}
$$
where $\vartheta(X)=\sum_{p\le X}\ln p$. The small primes cost one copy of this sum for the entire set. We only need $\vartheta(X)\le4X$, which follows by bounding the product of primes in $(n,2n]$ by $\binom{2n}n\le4^n$ and rounding $X$ up to a power of two.

## Distinct linear factors, even for a very biased word

For $s\ge0$ let $D_s=2^s d_{t+s}-3^s d_t$. Then $D_0=0$, $D_{s+1}=3D_s+2^s w_{t+s}$, and $0\le D_s<3^s$. At time $t+s$ the consecutive integers $d_{t+s}$ and $x_{t+s}$ correspond to the two endpoints of
$$
 J_s=[D_s/3^s,(D_s+2^s)/3^s].
$$
The next interval keeps the left endpoint for digit 0 and the right endpoint for digit 1. In either case the new endpoint lies strictly inside $J_s$. Since the intervals are nested and the new point becomes an endpoint, it cannot be a new point again. The form corresponding to that new endpoint is
$$
 L_s(X,Y)=3^{s+1} X+(D_{s+1}+2^{s+1}(1-w_{t+s}))Y,\qquad
 L_s(d_t,1)=2^{s+1} M_{t+s}.
$$
These forms therefore have distinct roots in projective space, all finite.

Apply the moving-form theorem to the squarefree degree $k+1$ form
$$
 F(X,Y)=Y\prod_{i\in S} L_{i-t}(X,Y),\qquad P=(d_t:1),
$$
where $k\ge2$ is fixed. Its coefficient height is at most $k((u+1)\ln3+\ln2)$ by multiplying coefficient one-norms. Its prime count at $P$ is at most $\ln 6+\ln\rho(\prod M_i)$, since primitive normalization cannot introduce new prime divisors of the evaluated integer. With the theorem's parameter $\eta=1/2$ and $d_t\ge7(3/2)^t$ this yields
$$
 (k-3/2)at\le \ln\rho\left(\prod_{i\in S} M_i\right)+A_k(1+u). \tag{3}
$$
Importantly the constant is uniform in the varying word and the chosen indices. An ordinary three-term abc estimate applied separately to each $M_i$ would lose the sharing of prime divisors in (2).

Choose $k$ with $k(a-b)>3a/2+4C$. Equations (2) and (3) contradict each other for sufficiently large $t$ and $0\le u\le\delta t$ with sufficiently small fixed $\delta>0$. In detail, choose $\delta$ so that $(kb+4C)(1+\delta)+A_k\delta<(k-3/2)a$ and then absorb the sublinear terms. Cover each dyadic interval by a bounded number of such windows. Each contains fewer than $k$ misses, proving (1).

## Exact finite check and the open step

For $C=1,c=4/5$ the [integer check](check_discoveries.py) removes all powers of primes shared with $6i!$ or the product over the preceding window by repeatedly taking gcds. A remainder greater than one is exactly the required witness. No primality heuristic or floating-point cutoff is used. The calculation checks the sufficient inequality before comparing to the true parity score.

Through $N=5000$ this gave 2,533 positive-side witnesses and 2,467 negative-side witnesses with zero missed steps. The smallest certified balance divided by length was $17/46$ at length 46. Running `python3 -c 'from check_discoveries import check_forms; check_forms()'` additionally checks 229,376 forms over all 16,384 words of length 14. These calculations only test finite identities and inequalities.

The unresolved issue is a **directional** estimate. The proof ensures that almost every step admits a large prime on one of the two sides. It gives no reason yet that the $d$ side receives a third of all steps. Interchanging the role of the two endpoints in the nested-interval argument leaves the height estimates unchanged. The exact starting pair $(7,8)$ must still enter such an estimate.
