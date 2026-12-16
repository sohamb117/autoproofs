# A 3.75d survival window for most odd steps, uniform in the origin

This unconditional estimate uses the two-window question from [the circular projection argument](circular.md). It trades uniformity in the step for a longer horizon and a direct elementary proof. It includes a progression through 7 with its initial parity word prescribed.

Let $T(x)=\lceil3x/2\rceil$ and count odd inputs among the first $n$ iterates including the starting value. Set
$$
 D=2^d,\qquad r=\lceil1.585d\rceil,\qquad W=2d+r.
$$
For all sufficiently large $d$, apart from a fraction at most $2^{-10^{-9}d}$ of odd steps $a$ modulo $2^W$, the following holds **simultaneously for every integer origin $u$**. Among $0\le z<D$, the fraction for which $u+az$ has fewer than $n/3$ odd inputs at some length
$$
 d\le n\le\lfloor 3.75d\rfloor
$$
is at most $2^{-10^{-9}d}$. One may take any integer lift of a good step. The estimates use only parities through $W$, even for later horizons.

## A common collision bound for all translates

Count ordered pairs $z,z'$ that agree on a block of $l$ parity bits beginning at time $d+s$. Use $(s,l)=(0,d)$ and $(d,r)$. We construct a single upper bound $C_{s,l}(a)$ independent of $u$, with
$$
 \mathbb E_a C_{s,l}(a)\le D+12\,2^{2d-l}(3/2)^s. \tag{1}
$$

The first $d$ bits $w$ are a bijection of $z$ onto binary words since agreeing through $j$ bits is equivalent to congruence modulo $2^j$. Write $P(w)=\sum_{i<d}2^i3^{d-1-i}w_i$. Then
$$
 2^d T^d(u+az)=3^d(u+az)+P(w).
$$
For distinct indices put $j=v_2(z-z')<d$. The first difference of $w,w'$ is at $j$. Let $B_{s,l}$ be all differences $y-y'$ modulo $2^{s+l}$ for which $T^s(y)\equiv T^s(y')\pmod{2^l}$. This includes the difference after $d$ steps of any colliding pair.

**Real estimate.** Reduce $y,y'$ separately to $[0,2^{s+l})$ without changing the test. Since
$$
 0\le T^s(y)-(3/2)^s y\le (3/2)^s-1,
$$
their image difference equals $k2^l$ with $|k|<3^s$. Indeed the map is increasing and its values at the two endpoints $0,2^{s+l}$ are $0,3^s2^l$. Thus $y-y'$ lies within strictly less than one of $(2/3)^s k2^l$. Each $k$ allows at most two integers, giving $|B_{s,l}|\le4\cdot3^s$. For $s=0$ one may just take $\{0\}$.

Include $D$ diagonal pairs. To bound the others sum one for each ordered pair of first words, each possible $v=z-z'$ with $0<|v|<D$ and order $j$, and each $b\in B_{s,l}$ satisfying
$$
 3^d a v+P(w)-P(w')\equiv2^d b\pmod {2^{d+s+l}}. \tag{2}
$$
This is a common majorant because for any fixed origin every word occurs only once. There are $2^{2d-j-1}$ ordered word pairs at $j$, exactly $2^{d-j}$ possible signed $v$, and each congruence has probability $2^{1+j-d-s-l}$ over the odd steps. The last assertion uses the exact order $j$ of the word difference. Summing gives even the constant 8 in place of 12 in (1). Thus both common majorants have mean at most $13D$. Here $3/2<2^{.585}$.

By Markov and a union bound, except for a fraction at most $26\cdot2^{-4\cdot10^{-9}d}$ of steps both collision counts are at most $D2^{4\cdot10^{-9}d}$, uniformly in the origin. For such steps any set of $M$ output words in either block captures a fraction at most
$$
 (M2^{4\cdot10^{-9}d}/D)^{1/2} \tag{3}
$$
by Cauchy–Schwarz.

## From blocks to all intermediate horizons

In each of the first two length-$d$ blocks require every prefix of length $i$ to contain at least $i/2-.0001d$ odd inputs. The fraction of binary words violating this is at most $d\exp(-2\cdot10^{-8}d)$ by the fair-bit exponential bound. The first block is uniform and the second obeys (3). Together these exclusions cost less than $2^{-2\cdot10^{-9}d}$ for large $d$. The remaining indices survive at all lengths from $d$ through $2d$ and already have at least $.9998d$ odds there.

Require the third block to contain at least $.1584r$ odds. Its forbidden word count is at most $2^{r h(.1584)}$, with $h$ the binary entropy and $1.585h(.1584)<.9993$. Thus (3) gives an exponentially small exclusion. The total now exceeds $1.25d$ because $.9998+1.585\cdot.1584>1.25$. This suffices through $3.75d$ after the third block.

To cover the interior of that block, a failure after $i$ of its bits would require fewer than $(i-.9994d)/3$ odds there. This is impossible for $i\le.9994d$. For greater $i$ this is below $.124i$ for all large $d$. The corresponding full-word count is at most
$$
 \sum_{i>.9994d}2^{r-i+i h(.124)}
$$
where $i\le r$. For a sharper estimate at short lengths, split at $1.2d$ and $1.4d$. For the three pieces respectively use upper proportions $.056,.096,.124$. The losses $i(1-h(p))/d$ are at least $.9994(1-h(.056)),1.2(1-h(.096)),1.4(1-h(.124))$, each above $.62$. Hence this count is at most $r2^{r-.62d}$. Applying (3) and combining proves the result.

## Consequences for actual multipliers and the limitation

For an arbitrary fixed prefix length $L$ and odd $b$, the multipliers $1+2^L b z$ give shifted states at time $L$ equal to
$$
 T^L(7)+7\cdot3^L b z.
$$
For almost all odd $b$ in the stated quantitative sense the theorem applies. If the prefix survives, the proportion of these multipliers with a first failure anywhere from $L+d$ to $L+\lfloor3.75d\rfloor$ is bounded as above. Earlier failures are allowed when applying the local bound. In fact the same good steps work for every surviving starting prefix with this step after shifting.

For $b=1$ the result holds for all but a fraction at most $2\cdot2^{-10^{-9}d}$ of lengths $L$ in any full period of $2^{W-2}$ consecutive lengths. Indeed 3 has order $2^{W-2}$ modulo $2^W$ by $v_2(3^{2^j}-1)=j+2$ for $j\ge1$ (successive squaring), so these steps occupy half the odd residues and the factor 2 suffices. 

**Logarithmically short continuations at multiplier one.** Take $X$ large and $d=\lfloor (\log_2 X)/4\rfloor$. For all but $O(X^{1-2\cdot10^{-10}})$ of the integers $L\in[X,2X)$ the conclusion applies with $b=1$, and in fact simultaneously for every integer $d'$ from $\lceil .9d\rceil$ through $d$ in place of $d$. Indeed each period length is $O(X^{.89625})$, and one can cover the interval by full periods of total length $O(X)$ separately for each $d'$. Sum the geometric bounds starting at $\lceil .9d\rceil$. This tests actual multipliers $1+2^L z$ with only logarithmically many free bits, even though the prescribed prefix is of length comparable to $X$.

[Exact checks](check_stride_windows.py) certify the entropy margins with rational bounds and compare the witness count against actual collision counts on 90,632 small pairs of origins and steps for $1\le d\le4$.

The theorem leaves $z=0$ unresolved. It does not give a uniform constant for the [shared-prime inequality](shared_primes.md) or exclude a single exceptional seed. It strengthens the length of the previous local window from $2.460d$ for controlled powers of three to $3.75d$ for typical steps. The hypotheses on the steps differ.
