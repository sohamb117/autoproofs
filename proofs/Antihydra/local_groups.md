# Superquadratic exceptional degree with local integer groups

Research reduction for review. The construction below is elementary. The [SharpHigherABC statement checked at MIT, lines 378–392](https://math.mit.edu/~drew/abc/index.html) allows an unspecified exceptional degree and height constant. It supplies neither of the rates required at the end.

## Result

Let $d_0=7$, $2d_{i+1}=3d_i+w_i$, $w_i=d_i\bmod2$. All logs are binary. Suppose that at length $n$ there are exactly $(n-1)/3$ ones and $\ell=\log n\ge65536$. This includes any first failure in that range. Put $J=\max\{i<n:w_i=1\}$, $M_i=2^i3^{J-i}$ and
$$
 H=7\cdot3^{J+1}+\sum_{i=0}^J w_i M_i=2^n v,\qquad
 v=d_n/3^{n-1-J}<8(3/2)^n .
$$
The trailing zeros give integral $v$. Use the exact geometric identity
$$
 7\cdot3^{J+1}=6\cdot3^{J+1}+\sum_{i=0}^J M_i+2^{J+1}.
$$
Call the one copy of $M_i$ in this last sum the seed copy. The other copy, when present, is the marked copy. We leave the $2^{J+1}$ with the last digit, making its total coefficient 4. **Only seed copies can move**. The initial term $6\cdot3^{J+1}$ stays in the first group, and every marked copy stays at its original position in the ordered partition.

There is one $q<.988n/\ell$ and a family of partitions into $q$ positive entries, together with their permutations, satisfying the following properties.

1. Each group before exchanges consists of consecutive positions (the first may contain just the initial term). A seed copy may move one group left. Every group even after exchanges uses digit positions spanning at most $11\ell$ consecutive indices. All coefficients are integers. The original endpoint $H$ is unchanged.
2. For every nonzero homogeneous polynomial of degree at most $D=\lfloor q^{2.039}\rfloor$ in the positive entries, some list escapes its zero set.
3. Adjoin $-H$ and divide by the common gcd. With $H_*$ the maximum magnitude and $R_*$ the radical of the product of the primitive entries, **every** list satisfies
$$
 H_*>2^{.005n}q!\,R_*^{1.01}.
$$

The previous [chain construction](chain.md) with rational transfers reached degree $q^{1.021}$. The [whole consecutive construction](whole.md) reached degree $.159n$ and used a different endpoint. The local exchange here crosses a boundary, so the new degree does not apply to purely consecutive groups. The [smooth lifting obstruction](smooth_chain.md) uses denominators growing exponentially with $n$, which this family excludes.

## 1. Interpolation with a shared budget

Build groups from right to left. When $j$ groups remain, choose an integer $r_j\ge0$, with
$$
 \sum_{j=2}^q j r_j\le D.
$$
Given the earlier decisions in this procedure, the candidate values $c_{r_j}$ of the next entry must be distinct. Require them to have a common 3-adic valuation, strictly smaller than that of any entry still to be formed on their left, for every choice. Also require the first entry to exceed the sum of all others.

Then the family with permutations escapes every homogeneous polynomial of degree at most $D$. Here is the argument from [weighted interpolation](whole.md) in a form allowing choices that change the number of positions consumed. Distinct entries make a relation of minimum degree symmetric, by subtracting a transposed copy and dividing by the difference of the two coordinates. A nonzero homogeneous polynomial remains nonzero on the affine hyperplane of fixed nonzero total.

For symmetric polynomials on this hyperplane induct on $j$ at remaining degree budget $B$. For $j=1$ the assertion is evaluation at one point. For $j\ge2$, suppose the factors $\prod_{i=1}^j(x_i-c_u)$ have already been divided out for $0\le u<t$. None vanishes on any later choice, by distinctness of candidates and the valuation condition. Restrict the quotient to $x_j=c_t$. The remaining symmetric polynomial has degree at most $B-jt$, and vanishes on the full induction family with that budget, so vanishes identically there on the sum hyperplane. This gives the linear factor $x_j-c_t$ and its permutations. These factors are nonassociate for $j\ge3$. When $j=2$, every candidate is less than half the remaining total by the first-entry condition. Thus $j$ factors are gained at each step. After $t=\lfloor B/j\rfloor$ the degree is exhausted. This proves the assertion.

## 2. Cheap choices at most boundaries

Give digit $w$ cost $\alpha+w$, $\alpha=\log(3/2)$. This is the code length from the critical tilt $\Pr(1)=1/3$. Starting at $J$ and going left, cut immediately upon collecting cost $W=.93\ell$ or more. There are $k$ complete blocks of cost in $[W,W+\log 3)$ and a possible remainder on the left. Each complete block has length between $.586\ell$ and $1.6\ell$. Since the total cost is at least $(n-1)/3$ and less than $.9183n$,
$$
 .35n/\ell<k<.988n/\ell.
$$
Set $B_0=\lfloor.04\ell\rfloor$. A regular group takes one such block and receives any seed copies passed from its immediate right. From the leftmost $B_0$ digits of the block it sends a subset of seed copies one group left. Within each of the two digit types it sends exactly half the available copies rounded down. This permits at least
$$
 A=\left\lfloor\frac{2^{B_0}}{(B_0+1)^2}\right\rfloor
$$
different choices, by the central binomial coefficient bound. Use a deterministic ordering and take the first $A$ choices. Distinct subsets give distinct values by the least index of disagreement at 2. Choices $0\le r_j<A$ can be implemented this way.

### Counting the regular coefficients

Consider a regular group receiving copies from another regular block or no copies. Strip off the powers of two and three at the extremes of its allowed span. Its remaining coefficient is determined by three strings:
* on the leftmost $B_0$ digits the residual coefficients in $\{0,1,2\}$,
* on the rest of the original block the digits $w$,
* on the next $B_0$ positions the binary mask of incoming copies.

Pad a missing incoming string by zeros, charging the special last position separately by a flag. Equivalently extend the formal span beyond $J$ by $B_0$ zero digits, adding only a power of 3 in the coefficient calculation. The last position is never among the outgoing digits.

If there are $f$ ones among the outgoing positions, then the residual string has $\lfloor(B_0-f)/2\rfloor$ zeros and $\lceil f/2\rceil$ twos. Under independent probabilities $(.4,.5,.1)$ for $(0,1,2)$ its negative log probability is at most
$$
 \tfrac12(1+\log 2.5) B_0 + f + 2.
$$
Indeed relative to the all-one string a zero costs $\log 1.25$ extra and a two costs $\log5$ extra. The remaining original digits cost at most $W+\log3-\alpha B_0-f$. Charge $B_0$ bits for the incoming mask. Thus for each fixed block length and last-position flag the total cost is below
$$
 W+1.577 B_0+4 < .994\ell .
$$
The probabilities sum to one, so at most $2^{.994\ell}$ descriptions occur for each length and flag. The cancellation of $f$ in this estimate allows the same bound for atypical blocks.

## 3. Paying for the rare expensive choices

Let
$$
 R=\left\lceil\sqrt{2 k^{2.039}/A}\right\rceil,\qquad q=k-12R+1 .
$$
Then $R/k<1.2\cdot10^{-6}$, since $A\ge 2^{.04\ell-2}/(B_0+1)^2$ and
$$
 R/k\le 1/k+3(.04\ell+1)2^{-.0005\ell}.
$$
The second term is below $1.08\cdot10^{-6}$ at the stated cutoff and decreases thereafter.

Form $k-15R$ groups from the right first. A choice $r_j<A$ takes a regular block as above. For $r_j\ge A$ take **four** consecutive complete blocks and permit any subset of the leftmost $\lceil2.05\ell\rceil$ seed copies to pass left. This leaves the rightmost position untouched, since the length is at least $4(.586)\ell$. There are more than $D+1$ subset values available, since $q<n$. After discarding at most $A$ values coinciding with regular choices there are enough distinct values for all larger indices.

If $z$ expensive choices occur, the budget gives $Az^2/2\le D\le k^{2.039}$, so $z\le R$. This also holds during construction. After these decisions $15R-3z$ complete blocks remain. Use exactly $3R$ further groups, taking four or five complete blocks each in a fixed order depending on $z$. This fits since the required total lies in $[12R,15R]$. For these groups every index uses the large subset rule, with no need to exclude regular choices. The first entry receives the remainder, the initial term and any incoming copies. The total number of entries is $q$.

For the interpolation check, after all decisions farther right, the rightmost occupied digit of the current group is fixed. If the incoming set is nonempty it determines that digit. Otherwise it is the rightmost digit of the next complete block. Its coefficient is 1, 2 or 4, hence a unit at 3. All positions still available to groups on the left are strictly earlier than this digit. The fixed initial term also has larger 3-adic valuation. This proves the valuation condition for every candidate. The first entry exceeds half the total since $H<8\cdot 3^{J+1}$. The longest possible span is at most $5(1.6)\ell+\lceil2.05\ell\rceil<11\ell$. This proves properties 1 and 2.

## 4. Radical budget

The first entry, the $z+3R$ large groups and the regular groups receiving from them cost at most $8R+1$ individual coefficients outside the dictionary. After stripping 2 and 3, a group of span $h$ costs at most $\log(4\cdot3^h)$ bits, by summing the geometric series. For the first entry one may use $8\cdot3^h$ including the seed. Thus $18\ell$ bits suffice per coefficient. If $g$ is the common gcd, $3\nmid g$ by the terminal digit. Dividing the first entry by $g$ saves $\log g$ in its upper bound after removing the common power of 3 from that entry.

There are at most $4\ell\,2^{.994\ell}$ dictionary coefficients, each costing at most $18\ell$ bits. Including the negative sum and primes 2 and 3 yields
$$
 \log R_*\le\log v-\log g+3+
 18\ell(8R+1+4\ell\,2^{.994\ell})
 <\log v-\log g+.0002 n .
$$
The last comparison uses $R<1.2\cdot10^{-6}n/\ell$ and $\ell\ge65536$. Since $\log H_*=n+\log v-\log g$, $\log v<.585n+3$, and $\log(q!)\le q\ell<.988n$,
$$
 \log H_*-1.01\log R_*-\log(q!)
 > (1-.00585-.988-.000202)n-.03>.005n .
$$
The extra $.01\log g$ is nonnegative. This proves property 3.

## 5. What a proof still needs

A sufficient estimate for the indicated large horizons is the following. For each $q$ give one nonzero homogeneous polynomial of degree at most $q^{2.039}$ whose complement satisfies
$$
 H_*\le 2^{.005n}q!R_*^{1.01}
$$
on the local integer partitions in property 1 of genuine seed-seven prefixes with $q<.988n/\ell$. This formulation requires no density hypothesis on the prefix. Proving it would contradict properties 2 and 3 at a first failure. The checked statement does not supply it. Neither is it enough to check polynomials whose degree is at most the number of available digits. The large cutoff and the range below it both remain obstacles.

The [integer tests](check_local_groups.py) check the radical bookkeeping bounds, the mask probabilities, and tiny interpolation matrices for adaptive blocks. They are separate from the proof.

## 6. Why the unrestricted theorem cannot currently bridge the gap

The shared budget gives a stronger obstruction than the quadratic construction in [chain.md](chain.md). Fix $\epsilon>0$ and $0<c<1/(6(1+\epsilon)^3)$. For all sufficiently large $q$, **any** exceptional polynomial giving a uniform bound $H_*\le C_q R_*^{1+\epsilon}$ for arbitrary positive rational $q$-tuples off its zeros must have degree greater than $\lfloor c q^3\rfloor$. This allows $C_q$ to grow arbitrarily fast. At $\epsilon=.01$ one may take $c=.16$.

Indeed set $D=\lfloor cq^3\rfloor$ and take all vectors with $\sum_{j=2}^q j r_j\le D$ as in section 1. Set $A=2^L$ with $L$ arbitrarily large after fixing $q,D$. Define $t_q=1$ and recursively $t_{j-1}=3^{r_j}t_j$ for $q\ge j\ge2$. Use the list
$$
 x_1=1-t_1/A,\qquad x_j=(A t_{j-1}-t_j)/A^j\quad (2\le j<q),\qquad
 x_q=t_{q-1}/A^{q-1}.
$$
It telescopes to 1. For $A>2\cdot3^D$ all entries are positive with $x_1>1/2$. The candidate $x_j$ for fixed suffix depends strictly increasingly on $r_j$. The 2-adic orders are $-jL$ for $1\le j<q$ and $-(q-1)L$ for the final entry. The tie at the final pair means the valuation test from section 1 cannot be used directly. Instead all the candidate intervals are strictly ordered in ordinary size for $A>4\cdot3^D$. For $2\le j\le q$,
$$
 \tfrac12 A^{1-j}\le x_j\le 3^D A^{1-j}.
$$
Thus no later candidate in the interpolation proof coincides with any earlier entry, including for the final pair. This is the only use of the valuation separation in that proof. All permutations of these lists therefore escape degree $D$.

Clearing $A^{q-1}$ gives primitive height $A^{q-1}$ by the odd last numerator. Apart from 2 and 3 the prime factors are among those of $A-t_1$ and $A3^{r_j}-1$ for $2\le j<q$. If $h$ different nonnegative indices occur among the latter, their least possible contribution to the weighted budget is
$$
 \sum_{j=2}^{h+1}j(h+1-j)=h(h-1)(h+4)/6.
$$
This follows by choosing the smallest distinct indices and assigning them in reverse order to the smallest weights. In particular $h\le(6D)^{1/3}+1$. Hence
$$
 \log R_*\le (1+h)L+O_q(1),\quad
 \log H_*=(q-1)L.
$$
The coefficient of $L$ in $\log H_*-(1+\epsilon)\log R_*$ is uniformly positive for sufficiently large $q$ by the strict bound on $c$. Choose $L$ so every tuple violates the proposed constant. This proves the obstruction. It applies to an unrestricted rational specialization with the polynomial evaluated in the positive entries. It makes no assertion that the artificial examples occur as bounded local groups on the fixed orbit.

In particular a matching superquadratic bound from section 5 has to exploit the local arithmetic restrictions, even if the height constant issue were resolved separately.

[Finite test on the actual orbit](local_smooth.md). At a surviving million-step horizon the same local class defeats the height target through degree 81,915,000. This is below the proposed degree and outside the asymptotic range.
