# Reading the direction of a block from two cubic radicals

Research argument for review. The analytic input is the [moving binary forms statement, lines 179–188](https://raw.githubusercontent.com/openai/math/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex) in the December OpenAI abc manuscript. I have not verified its proof. The finite field result at the end is elementary.

Let $d_0=7$, $d_{i+1}=\lceil3d_i/2\rceil$, $w_i=d_i\bmod 2$. Use natural logs. Write $e=e(t,h)=\sum_{i=t}^{t+h-1}w_i$. Consider the fixed cubics
$$
 F_+(x)=(x+4)(x+6)(x+9),\quad
 F_-(x)=(x-3)(x-5)(x-8)=-F_+(-1-x).
$$
For $Z\ge3$ define
$$
 L_\pm(t,h;Z)=\sum_{p>Z,\ p\mid\prod_{i=t}^{t+h} F_\pm(d_i)}\ln p.
$$
Count each prime once per sign. There are $h+1$ inputs to each product. None is a root since the orbit jumps from 7 to 11 and increases thereafter.

## Exact eventual recovery

For each fixed positive $h$, assuming the moving forms statement, for all sufficiently large $t$,
$$
 \boxed{e(t,h)=\operatorname{round}\left(\frac h2+
 \frac{L_+(t,h;3)-L_-(t,h;3)}{4\ln d_t}\right).} \tag{1}
$$
The number inside the rounding differs from the answer by at most $1/4+o_h(1)$. A single cubic suffices if a one-sided error is preferable. For fixed $h$ the quantity
$$
 \frac{L_+(t,h;3)/\ln d_t-3-h}{2}
$$
lies between $e-1/2-o_h(1)$ and $e+o_h(1)$. Threshold it at quarter offsets, i.e. add $3/4$ then take the floor. The proof also works with $Z=o(t)$ and $Z\ge3$.

**Counting repetitions.** At step $t+i$ the affine form for offset $r$ is
$$
 2^i(d_{t+i}+r)=3^i d_t+D_i+2^ir,\qquad
 D_i=\sum_{j<i}2^j3^{i-1-j}w_{t+j}.
$$
For an earlier offset $r$ and a later offset $s$ separated by $k$, their root parameters agree exactly if
$$
 s=(3/2)^k r-2^{-k}\sum_{j<k}2^j3^{k-1-j}w_{t+i+j}.
$$
In the positive set $4,6,9$ one step thus identifies $4\to6$ and $6\to9$ exactly on digit zero. After two steps the only possibility is $4\to9$ on 00, already the transitive chain. For $k\ge3$ the right side is at least $1+(3/2)^k(r-1)>9$. Reflecting $r\mapsto1-r$ complements every digit in this calculation. For both signs a step with two matches joins two distinct old classes to two different new entries. Consequently the numbers of distinct forms up to scaling are exactly
$$
 r_+=3+h+2e,\qquad r_-=3+3h-2e. \tag{2}
$$

**From roots to primes.** For either sign take the product of one form per class, homogenized, times the extra factor $Y$. This is a squarefree binary form of degree $r_\pm+1$, evaluated at $(d_t:1)$. At a prime above 3 its leading nonzero coefficient is a unit, and its evaluation vanishes modulo that prime exactly when the prime occurs in the radical. The missing 2 and 3 cost at most $\ln 6$. There are only finitely many forms for fixed $h$. The moving forms bound for every fixed $\epsilon>0$, and the elementary upper bound by the product, give
$$
 (r_\pm-1-\epsilon)\ln d_t-O_{h,\epsilon}(1)\le L_\pm(t,h;3)
 \le r_\pm\ln d_t+O_h(1).
$$
Taking the difference loses at most one unit asymptotically, since both losses lie in the same interval $[0,1]$ up to vanishing errors. Now $r_+-r_-=4e-2h$, proving (1). Removing primes through $Z=o(t)$ costs $O(Z)$ by the elementary Chebyshev bound.

## Growing blocks and larger primes

For $h\to\infty$, $h=o(\sqrt t)$, and $3\le Z=o(th)$, the same hypothesis gives uniformly
$$
 L_\pm(t,h;Z)=\big(r_\pm+o(h)\big)\ln d_t . \tag{3}
$$
Thus when $h=\lfloor t^{1/2-\delta}\rfloor$, $0<\delta<1/2$, one may throw away all primes through $t^{3/2-2\delta}$ and still recover the block frequency up to $o(1)$. This assertion does not use a growing degree in the moving forms theorem.

Indeed fix $k\ge2$, and split representatives arbitrarily into sets of $k$, omitting fewer than $k$. Each group gives at least $(k-3/2)\ln d_t-O_k(h+1)$ by the preceding argument with $\epsilon=1/2$, since its form height is $O_k(h+1)$. Two distinct representatives have coefficient determinant a nonzero integer of magnitude at most $20\cdot3^{2h}$. Any shared prime divides this determinant. Summing over pairs costs $O(h^3)$, including any overcount across groups. Discarding primes through $Z$ costs $O(Z)$ just once. Dividing the resulting loss by $h\ln d_t$ gives
$$
 O(1/k)+O(k/h)+O_k(h/t)+O(h^2/t)+O(Z/(th)).
$$
Take the limit first in $t$ and then in $k$. The matching upper bound follows by direct multiplication.

The arithmetic direction is now a comparison of Euler factors on opposite sides of $-1/2$. In particular the threshold for $e/h$ to exceed one third by a fixed margin corresponds to $(L_+-L_-)/(h\ln d_t)$ exceeding $-2/3$ by a fixed margin. No estimate of this sign is proved. The coefficients in (2) make clear why knowing only the sum of the two prime weights loses the answer.

## An unconditional finite field version for the whole prefix

For a prime $p>3$ put $S_p(N)=\{(2/3)^j d_j\bmod p:0\le j\le N\}$. At every $N\ge 1000$ one has
$$
 E_N(7)+1=\max_{3<p\le N^3}|S_p(N)|.
$$
Here $E_N(7)=e(0,N)$. Indeed the rational sequence is nondecreasing, with increment $2^j w_j/3^{j+1}$. Any spurious collision from $i$ to $j$ under reduction requires the prime to divide the strictly positive integer $\sum_{i\le v<j}2^{v-i}3^{j-1-v}w_v<3^{j-i}$. Hence the log sum over bad primes is at most
$$
 (\ln3) N(N+1)(N+2)/6.
$$
For $X=N^3\ge10^9$, $\vartheta(X)>.6X$ by the central binomial estimate
$$
 \vartheta(X)\ge2\lfloor X/2\rfloor\ln2-\ln(X+1)-\sqrt X\log_2X\ln X
$$
(the error divided by $X$ decreases here). This leaves at least one good prime above 3, proving the formula. The same prime recovers all shorter prefixes. This is a maximum over a finite set, and one witness suffices for a lower bound. The rational increments depend on the same orbit, so the assertion alone gives no one-third lower bound.

[The verifier](check_radical_balance.py) checks both root counts on all 32,766 words of lengths 1 through 14, and factors the cubic entries on small examples. With $h=4$, (1) fails at 5 of 101 starts through $t=100$ for seed 7, the last at $t=10$. At $h=20$ the last observed failure is at $t=76$ in the same trajectory through index 104. At seed 21 the first four digits have one odd input, and the exact ratio of the two prime products is $354445/90057049355$. These checks give no effective cutoff in (1).

### One much smaller witness

[The integer check](check_occupancy.cpp) uses only the prime 580001, verified by trial division. It computes the residues from the actual iterates and certifies
$$
 3(|S_{580001}(j)|-1)\ge j\qquad (0\le j\le10^6).
$$
At one million the set has size 334056, giving a balance lower bound of 2165. Throughout the second half of the range the smallest lower bound is 2164 at 999998. This illustrates that exact recovery is unnecessary for a lower certificate. The fixed prime cannot work for arbitrarily long horizons, since its set has at most 580001 elements. This test does not extend the known verification horizon.
