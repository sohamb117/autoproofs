# A short range of coupled pairs forced by a deficit at seven

This is a pointwise reduction. It uses the gap seven of [the earlier pair argument](shifted_pairs.md) and removes the identical-pair contribution by averaging differences over a short progression. The short objects are pairs in a signed recurrence. They need not be failing multipliers in the original map. The missing upper bound is identified below.

Let $T(x)=\lceil3x/2\rceil$, $N=3k+1$, $Q=2^N$, and let $E_i$ count odd inputs before time $i$ from 7. For $x>0$ start a random pair at $(x,x+7)$. At each of the next $N$ steps use the following rules on the current pair $(l,u)$.

* Odd lower and even upper kills the pair.
* If the lower is even, apply $T$ to both.
* If both are odd, choose a common fair sign $s=\pm1$ independently and replace the pair by $((3l+s)/2,(3u+s)/2)$.

Write $P(x)$ for the probability of reaching the end. The rules do not use a list of parity positions from 7.

## An exact test and an amplification

Let $k+1\le d\le N$, $D=2^d$, $R=2^{d-k}$. For any positive odd $b$ put
$$
 S_b=2\sum_{1\le j<D}(1-j/D)P(bj).
$$
Then
$$
 \boxed{E_N\le k\quad\Longleftrightarrow\quad S_b\ge R-1\text{ for every odd }b.}
$$
In particular $d=k+1$ requires only the threshold 1. For $d=k+2$ the threshold is 3. To rule out failure it suffices to bound this weighted sum by less than 3 for **one** spacing at each candidate $N$. If $E_N\ge k+1$ and $R>2$, the fraction of odd spacings modulo $Q$ reaching $R-1$ is at most $1/(R/2)$. With $d=k+10$ this is at most $1/512$.

If a failure occurs, then even at $b=1$ there are at least $(R-1)/2$ distinct positive starts $j<2^d$ admitting surviving pairs. For instance $d=\lceil .4N\rceil$ forces exponentially many starts at this short scale. Also, under failure, every set of $2^k+1$ distinct residues contains two whose difference admits a surviving pair. The pair dynamics still carries information about seven, so none of this proves an upper bound for $S_b$.

## Proof

Write $w_i=T^i(7)\bmod2$ and let $A$ contain all residues modulo $Q$ whose $T$-parities are zero wherever $w_i=1$. The parity map bijects onto the binary cube by the first differing bit, so $|A|=Q2^{-E_N}$. Put $M=|A|$.

For uniform $v$ in $A$ follow $T^i(v+x)-T^i(v)$. When this difference is even it scales by $3/2$; when odd it branches with sign plus for an even base and minus for an odd base. Requiring $v+x\in A$ means exactly that the difference must be even wherever $w_i=1$. At the other positions the base parity is independent and fair. In the pair rules the difference between the upper and lower coordinates follows $T^i(7)$ until killed, including on common minus steps. Thus the lower coordinate evolves exactly as the difference above, with the same killing rule. This proves the autocorrelation identity
$$
 P(x)=|A\cap(A-x)|/M.
$$
It also extends $P$ evenly and periodically with $P(0)=1$.

For any $D$ translates of $A$, the occupancy counts on $Q$ residues sum to $DM$. Their sum of squares is at least $(DM)^2/Q$. Use the translates by $0,b,\ldots,(D-1)b$, then remove the $DM$ diagonal pairs. This gives
$$
 S_b\ge D2^{-E_N}-1. \tag{1}
$$
The same count for arbitrary distinct translates proves the difference-set assertion.

For the converse take the uniform mean over odd $b$. The $j$'s of exact valuation $t<d$ have triangular weights $2(1-j/D)$ summing to $D/2^{t+1}$ by reflection. Each $bj$ is uniform on the residues of that valuation. Consequently
$$
 \mathbb E_b S_b=\frac DQ\sum_{D\nmid x}P(x)
 =D2^{-E_N}-2^{E_d-E_N}. \tag{2}
$$
Indeed $\sum_x P(x)=M$ and the residues of $A$ modulo $D$ have $2^{d-E_d}$ equally occupied classes by the free bits. Thus if $E_N\ge k+1$ the mean is strictly below $R/2\le R-1$. Subtract (1) from (2) and apply Markov to get the exceptional fraction claimed above, since $R-1-(D2^{-E_N}-1)\ge R/2$.

In particular the two-sided assertion does not require any number theory hypothesis. It would be incorrect to infer the converse at spacing one alone. With 7 replaced by $7\cdot5739=40173$, $N=16,d=7$, all prefixes survive and $S_1=2165/512>3$. For the requested adversarial input 21 at $N=4,d=3$, $S_b=3$ for every odd spacing.

## A sparse test using quadratic primes

Assume the quadratic-field and rational cases of [the reported extended RH](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L223-L245). I have not audited that formalization. Fix $N\ge10^6$ and $k+21\le d\le N$. Put $t=d-k-20$, $B=2^t$, so $R=2^{20}B$. For $1\le j<D$ set
$$
 C_j=(64D+j)(64D+j-7).
$$
Draw a list of $t$ independent primes in $(N^{10},2N^{10}]$ weighted by $\ln p$, and label $j$ by the $t$ Legendre signs of $C_j$, discarding zeros. For each sign vector $s$ let $W_s$ be the part of $S_b$ with that label. Call the list successful for $b$ if at least 90 percent of signs have
$$
 W_s\ge .75\cdot 2^{20}.
$$

* If $E_N\le k$, for **each** odd $b$ a random list is successful with probability above $.99$.
* If $E_N\ge k+1$, there exists an odd $b$ for which **no** list can be successful.
* Consequently a collection of just $N$ lists exists that works simultaneously for every odd spacing in the deficit case. One may even choose a common collection ahead of time for all possible length-$N$ gap words with at most $k$ ones.

To verify this, the [quadratic determinant and prime estimates](gap_sieve.md) apply to $64D+j$ instead of $64Q+j$. The ratio of the largest to smallest doubled shifted coordinate is below 1.02. Hence the $C_j$ are nonsquares in pairwise distinct rational square classes. The bound $\ln(4C_j C_l)<4N$ holds. Using [Grenié and Molteni, Corollary 1.2](https://sites.unimi.it/molteni/research/papers-pdf/33-molteni-Explicit_versions_of_the_prime_ideal_theorem_for_Dedekind_zeta_functions_under_GRH.pdf#page=3) as in that proof gives relative error below $N^{-3}$ for one sign or a pair of signs at distinct indices per draw. After $t\le N$ draws the relative errors for a prescribed label and a joint label are below $\epsilon=3/N^2$.

In the deficit case write $S=S_b\ge R-1$, $m=S/B$, and $a_j=2(1-j/D)P(bj)\le2$. Then
$$
 \mathbb E(W_s-m)^2\le 3\epsilon m^2+2(1+\epsilon)m
$$
by expanding the square and using $\sum a_j^2\le2S$. Since $m\ge2^{20}-1$, a deficient sign differs from $m$ by more than $.24m$. The expected fraction of deficient signs is below $.00004$, so the probability of more than ten percent deficient is below $.0004$. Independent repetition and the union bound over at most $2^{2N}$ choices of word and spacing give the common collection. For the safe case (2) gives a spacing with $S_b<R/2$, while success would require $S_b\ge .675R$.

This formulation forces large total weight even after splitting the short indices into exponentially many prescribed quadratic sign classes. No assumption of independence of orbit digits has entered the argument. The prime labels alone give no reason one class must be light at seven.

## Checks

[check_short_pairs.py](check_short_pairs.py) computes the coupled recurrence and the autocorrelation independently, checks the lower bound and exact mean at small horizons, and verifies the surviving counterexample by integer arithmetic. The prime result is analytic and is not tested by these computations.
