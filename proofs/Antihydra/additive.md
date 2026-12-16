# Additive cancellation for exact Antihydra first failures

This research draft handles irregular parity words and an arbitrary surviving initial segment. It gives a distribution theorem for the two large tails of the [Dirichlet zero test](primitive_trace.md) close to its distinguished multiplier in both ordinary and 2-adic coordinates. The estimate is unconditional for the seed counts. It does not determine the value at the single multiplier 1. I have not checked priority.

## Result

Put $d=x-1$, $T(d)=\lceil3d/2\rceil$, $w_i=T^i(d)\bmod 2$. Start the walk at height 1 and add $3w_i-1$ each step. We study its first visit to zero. Take $N\equiv1\pmod3$ and fix any surviving prefix of length $L\le N/4$ with final height $h$. Let $m=N-L$, $Q=2^m$, $k=(m-h)/3$. Fix any integer $d_0$ with the prescribed prefix. All extensions have the form $d=d_0+2^L z$ with $z\bmod Q$. Let $A$ be the set of such $z$ giving first failure at $N$. Then
$$
 |A|=\frac hm\binom mk .
$$
For every odd-step progression $P=\{v+u t\pmod Q:0\le t<H\}$, $0\le H\le Q$, uniformly in all choices,
$$
 \left|\frac{|A\cap P|}{|A|}-\frac H Q\right|
 \le \exp(-0.0014\ln m\ln\ln m) \tag{1}
$$
for all sufficiently large $m$. In particular the relative error tends to zero if $H/Q\ge\exp(-0.0013\ln m\ln\ln m)$. The cutoff is ineffective. This strengthens the fixed-frequency argument in [the endpoint construction](endpoint.md) and applies to the entire first-hit set.

### Step 1. Swapping two steps without losing the stopping condition

The initial prefix gives $T^L(d)=T^L(d_0)+3^Lz$. For the remaining word $b_i=w_{L+i}$ the inverse rule is
$$
 T^L(d)\equiv-\sum_{i=0}^{m-1} b_i2^i3^{-i-1}\pmod Q.
$$
This is bijective since the first differing bit gives the exact valuation of the difference. The first-hit count follows from the ordered forest formula in [the zero test](primitive_trace.md), now with $h$ roots. Draw the remaining bits independently with probability $p=k/m$ of a 1. Conditional on a first hit at $m$, this gives the uniform distribution on $A$. The conditioning probability is $(h/m)\Pr(\operatorname{Bin}(m,p)=k)\ge 1/(m(m+1))$ since $k$ is a mode. Also $1/9-O(1/m)\le p\le1/3$ by $1\le h\le2L+1$.

At nonzero frequency of conductor $2^J$ the phase is $e(uz/2^J)$ with $e(t)=\exp(2\pi i t)$ and $u$ odd. After absorbing the odd inverse of $3^L$ into $u$ and ignoring a constant phase, swapping 10 and 01 at $i,i+1$ changes the argument up to sign by
$$
 y_i=\frac{u3^{-i-2}\bmod 2^{J-i}}{2^{J-i}},\qquad 0\le i\le J-2.
$$
Choose disjoint such pairs with $\|y_i\|\ge1/5$, where the norm denotes distance to the nearest integer. At any starting height at least 2 the two mixed orders both stay positive and end at the same height. Their combined complex transition has absolute weight $2p(1-p)|\cos(\pi y_i)|$. At height 1 only an initial 1 can survive the first step of the pair, so the total absolute weight is at most $p$. Thus every selected two-step matrix has maximum absolute row sum at most
$$
 \lambda_p=1-2p(1-p)(1-\cos(\pi/5)).
$$
This uses transitions killed on reaching zero early and requires height zero exactly at the final step. Even for a pair at the end the two mixed paths from height at least 2 have identical admissibility. Single steps have norm at most one. Consequently $B$ disjoint pairs give
$$
 \left||A|^{-1}\sum_{z\in A}e(uz/2^J)\right|\le m(m+1)\lambda_p^B. \tag{2}
$$

### Step 2. A uniform lower bound on the number of useful pairs

Write $t_s$ for the centered representative of $u3^{s-J-2}\bmod 2^s$ for $2\le s\le J$. These are odd and satisfy
$$
 t_{s+1}=3t_s+2^s e_s,\qquad e_s\in\{-2,-1,0,1,2\}.
$$
Indeed $|t_{s+1}-3t_s|\le(5/2)2^s$. Every nonzero $e_s$ forces one of $|t_s|/2^s,|t_{s+1}|/2^{s+1}$ to be at least $1/5$. These are exactly the distances for pair starts $J-s,J-s-1$.

Here is the required estimate, uniform over all odd $u$:
$$
 \#\{2\le s<J:e_s\ne0\}\ge (c-o(1))\ln J\ln\ln J,\qquad
 c=\frac1{\ln 4\cdot\ln(4\cdot9^9/8^8)}>0.1593. \tag{3}
$$
Unlike the forward recurrence in [the orbit separation proof](distance.md), this one has a large valuation at 3. Use disjoint blocks $[s,s+T)$ with $s=2\cdot4^l$, $T=3s$, $s+T\le J$. Form the integer vector with first coordinate $t_{s+T}$ and other coordinates
$$
 -e_{s+r}2^{s+r}3^{T-1-r}\quad(0\le r<T,\ e_{s+r}\ne0).
$$
Its sum is $3^T t_s$. There is at least one error since $3^T>2^{s+T}$ and $t_s\ne0$. No nonempty subsum vanishes. Among noninitial terms the 3-adic valuations are distinct and below $T$. A vanishing sum containing the first term would leave complementary terms summing to $3^T t_s$, also impossible.

Write $n$ for the dimension. Use the coordinate forms at infinity and 2, replacing the first form by the full sum at 3 only. Put $b=\log_2 3$, $a=b-1$, $d=1/(8n)$ and $q=d\lfloor (T-1-r)/(Td)\rfloor$. When $T\ge40n$ the following entries bound the base-two logarithms of absolute values of the forms divided by $T$.

| Index | Infinity | 2 | 3 |
|---|---:|---:|---:|
| Initial | $4/3$ | $0$ | $-b$ |
| Other | $4/3+a(q+d)$ | $-4/3+q+d+1/(40n)$ | $-bq$ |

For the other rows use $s+r=4T/3-1-(T-1-r)$. The harmless upper correction at 2 accounts for the offset 1. At infinity the coefficient is at most 2, which already cancels that offset. The sum $S$ of the entries is at most $4/3-b+b/8+1/40<-0.02$. Subtract column means and divide by 8. The column ranges sum to less than 8, so these are admissible weights. At $Q'=2^{8T}$ the twisted height is at most $2^{TS/n}\le(Q')^{-1/(400n)}$ since outside places contribute at most one.

Apply [Evertse and Ferretti, Theorem 1.2 and (1.7)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4). The exceptional space is impossible by the subsum test. Exactly as in [the scale count](distance.md), each fixed table therefore accounts for $O(4^n n^{12}\ln^2(2n))$ possible block scales, including the initial range. There are at most $\binom{9n}{n}$ tables after sorting rows, independent of $u,J$. Smaller $T<40n$ add $O(\ln(2n))$ possible scales. Thus with $D=4\cdot9^9/8^8$ the number of scales with $\le K$ errors in **any** vector of this form is $O((K+2)^{16}D^K)$. Of $U=\ln J/\ln4+O(1)$ complete blocks only $o(U)$ can have $\le (1-\epsilon)\ln U/\ln D$ errors for fixed $\epsilon>0$. Summation proves (3).

### Step 3. From additive characters to progressions

Each large distance can account for at most two errors. Select the more numerous parity of pair starts among the large distances to ensure disjointness. Hence $B\ge(c/4-o(1))\ln J\ln\ln J$. For $J\ge m/3$, use (2), $1-x\le e^{-x}$ and
$$
 (c/4)(16/81)(1-\cos(\pi/5))>0.00150.
$$
This bounds every such normalized coefficient by $\exp[-(0.00150-o(1))\ln m\ln\ln m]$.

The normalized Fourier coefficients of the progression indicator have absolute sum $O(1+\ln Q)$ by the geometric series bound and the permutation of frequencies by its odd step. Those with $1\le J<m/3$ each have modulus at most $2^J/Q$, so their total is $O(2^{-m/3})$ by summing $4^J/Q$. Fourier inversion, retaining the constant coefficient $H/Q$, proves (1).

## Consequence for the proposed GRH mapping

Assume $4\le L\le N/4$ and 7 survives the first $L$ steps. Use the [primitive trace](primitive_trace.md) with each coefficient multiplied by $\chi(b)$, where $b=1+2^L z$. The trace exceeds $0.753$ exactly when $7b$ first fails at $N$, and is below $-0.753$ exactly when $7b+2^{N-1}$ does. All other values have magnitude below $0.247$. This uses the absolute tail bound in the trace identity, with the same weight on 7. The [reported GRH result](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean) permits real zero ordinates there. The character identity itself does not require GRH.

Take $d_0=7$. The two sets of $z$ are $7^{-1}A$ and $7^{-1}(A-Q/2)$ modulo $Q$. Consequently **both** tails have count
$$
 |A|\left(\frac H Q+O(\exp(-0.0014\ln m\ln\ln m))\right)
$$
on every odd-step progression of length $H$ in the $z$ coordinate. In particular take $z=0,1,\ldots,H-1$ with $H=\lceil Q\exp(-0.0013\ln m\ln\ln m)\rceil$. Both signs occur there for all sufficiently large feasible horizons. The multipliers agree with 1 in $L$ low bits and are $o(2^N/N^C)$ for every fixed $C$. One can additionally prescribe a residue class of $z$ modulo an odd integer by using a progression, subject to the same length requirement. The endpoint $z=0$ is the question we need to decide. The count cannot resolve that point.

[Small-case checks](check_additive.py) exercise the phase recurrence, subsums, swap matrices via grouping paths, and constants. They do not prove the asymptotic estimate.

The script also checks both multiplier sets against direct integer iteration on every $z$ in three small examples, 167,936 multipliers total. It uses the signed first-hit identity rather than numerically evaluating zeros.

| $N$ | $L$ | Count per sign | Least positive-tail $z$ | Least negative-tail $z$ |
|---:|---:|---:|---:|---:|
|16|4|33|55|2|
|19|4|182|2|385|
|22|5|320|55|407|
