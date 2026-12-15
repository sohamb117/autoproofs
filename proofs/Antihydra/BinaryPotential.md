# A restriction on binary digit potentials

Write $y=a-1$, $T(y)=\lceil3y/2\rceil$ and $g(y)=3(y\bmod2)-1$.
Thus $y_0=7$ and $g$ is the change in credit.

## Theorem

There is no function $P$ bounded below on the positive integers with
$P(Ty)\le P(y)+g(y)$ for every positive integer $y$, even just for
all sufficiently large $y$, that has the following approximation.

Read the ordinary binary digits of $y$ from least to most significant
through a fixed complete deterministic finite automaton starting at a
fixed state. Add real transition weights and a terminal weight.
The resulting sum must equal $P(y)+o(\log y)$ as $y\to\infty$.

This includes sums of fixed-window digit costs. The universal drift
hypothesis matters. The theorem does not test a potential restricted
to the orbit.

## Proof

Discard unreachable states. Let $M$ be the greatest mean weight of
a directed cycle. Subtract $M$ per edge. Every path now has weight
bounded above by a fixed constant $C$, by deleting cycles until it
is simple. Increase $C$ to be nonnegative. Terminal weights are
bounded. In particular $M\ge0$ since $P$ is bounded below.

We first prove that **every cycle in every bottom strongly connected
component has mean $M$**. Suppose one such component has a cycle of
strictly negative adjusted weight. From each state in that component
one can reach this cycle and repeat it sufficiently many times to
obtain weight below $-3C-1$. There is one word $W$ giving weight
below $-C-1$ simultaneously from all those states. Indeed, list the
states, and in turn append such a path from the current image of
each listed state. The portions preceding and following the designated
path each cost at most $C$.
Consequently any input staying in the component with $r$ disjoint
occurrences of $W$ costs at most $C-r$ in adjusted weights, by
splitting at those occurrences.

Choose a fixed low digit string reaching that component. Extend it
to $k$ bits representing $s$ with $0\le s<2^k$. Then
$$
 T^k(s+2^k w)=D+3^k w,\qquad D=T^k(s).
$$
Indeed each step removes a factor of two from the difference and
multiplies it by three. Toggling the last input bit toggles the
parity before the last step, so $D\bmod3$ can be chosen as either
0 or 2.

Fix an access path to a cycle attaining $M$, then repeat that cycle
forever. The resulting low-to-high binary sequence represents a
rational $R=p/q$ with $q$ odd in lowest terms, by summing the
geometric series modulo powers of two. Choose $D$ so $3\nmid p-qD$.
Thus $H=(R-D)/3^k$ has reduced denominator $Q=q3^k$.

Here is the needed digit fact. For fixed $k$, the binary digits of
$H$ read low first eventually repeat. As $k$ tends to infinity the
frequency of any fixed word of length $l$ in their repeating part
tends to $2^{-l}$, uniformly in the reduced numerator.
To see this, strip a digit $b$ by changing the current numerator
$h$ to $(h-bQ)/2$. Eventually $-Q<h<0$ since the iterates lie
between $h_0/2^j-Q(1-2^{-j})$ and $h_0/2^j$, are integral and are
units modulo $Q$. In that range they follow multiplication by
$2^{-1}$ modulo $Q$ with unique representatives. The next $l$ digits
encode $hQ^{-1}\bmod 2^l$.

Write $Q=d3^K$ with $3\nmid d$. Choose a fixed even $e>0$ with
$2^e\equiv1\pmod d$ and let $v=v_3(2^e-1)$. For $K>v$ the powers
of $2^e$ modulo $3^K$ are exactly the residues equal to 1 modulo
$3^v$. Cubing increases the valuation of the difference from 1 by
exactly one by binomial expansion, so the order is $3^{K-v}$,
the number of such residues. Sampling every $e$th step in each
phase therefore visits uniformly all representatives in one class
modulo $d3^v$ by the Chinese remainder theorem. This odd step size
gives counts differing by at most one among classes modulo $2^l$.
This proves the digit fact.

Fix $k$ large enough for $W$ to have positive frequency. For each
$N$ take $w=2^N+(H\bmod2^N)$ with residue in $[0,2^N)$.
The input $s+2^kw$ has adjusted cost at most $-\delta N+O(1)$ for
some $\delta>0$, since at least a fraction $1/|W|$ of occurrences
can be selected disjointly. The output $D+3^kw$ agrees with $R$ for
its low $N$ digits, so its adjusted cost is bounded in absolute
value independently of $N$. Both lengths are $N+O_k(1)$.
The increase of $P$ is at least $\delta N-o(N)$, contradicting
the upper bound $2k$ from drift. This proves the claim.

Finally choose a fixed string of length $j$ reaching a bottom
component, of value $u$. For each $k$ choose $2^j\le z<2^{j+1}$
with $3^k z\equiv u\pmod{2^j}$. The input $2^k z$ costs at most
$Mk+o(k)$ in original potential. The output $3^k z$ costs
$Mk\log_2 3+o(k)$ because after the fixed string all adjusted
cycles have weight zero, so both upper and lower adjusted path
bounds follow by cycle deletion. Yet the first $k$ steps are all
even in $y$, requiring a decrease of at least $k$. This contradicts
$M\ge0$.

## A different obstruction with no global drift requirement

No binary synchronous finite automaton can accept all the reachable
nonnegative pairs $(y_n,b_n)$ up to first failure, and accept only
pairs whose entire future stays nonnegative. This holds even without
closure of the accepted set under the transition. The digit strings
are padded on the high end with zeros to equal length, and the
encoding ends at the last nonzero pair. By reversal and determinization
we may read low digits first.

Indeed, suppose the automaton exists. Its acceptance of the initial
pair implies the entire orbit is safe. Since
$$
 y_n(2/3)^n=7+\sum_{i<n}(y_i\bmod 2)2^i/3^{i+1},
$$
the left side converges to a constant in $[7,8]$. Consequently every
fixed leading binary pattern starting with 1 occurs infinitely often.
For detail, $\log_2 y_n=n\log_2(3/2)+c+o(1)$ for constant $c$, and
the slope is irrational by prime factorization. The multiples of an
irrational number modulo 1 visit every open interval arbitrarily late.
Among enough multiples two lie closer than the interval length by
pigeonholing, and the positive difference of their indices gives a
nonzero signed step of that small size modulo 1. From any starting
index, taking that step up to one full circuit hits the interval.
Use an interval strictly inside the logarithmic mantissa interval
for the pattern to absorb the vanishing error.

Call a state live if it is reachable from the initial state and some
nonempty continuation with all credit bits zero and final height
bit 1 leads to acceptance. Every finite binary word can be read
entirely within the live states with zero credit bits. In fact
prescribe the leading 1 followed by the reversal of that word and
take a sufficiently late occurrence. The credit is at most $2n$
so that these high positions have zero credit bits. The leading 1
is still unread after traversing the word.

There is a live state from which all finite binary words stay live
when paired with zero credit bits. Otherwise, from each live state
there is a word exiting the live set. Track all possible live starting
states simultaneously, discarding paths at their first exit.
Repeatedly append a word killing one survivor. After at most as many
rounds as there are states this gives a word with no surviving path,
a contradiction.

Fix a prefix reaching this state, of length $k$ and values $(s,c)$.
For any $L$ and $0\le w<2^L$, append the $L$ digits of $w$ paired
with zeros and then a live continuation. Thus some accepted pair is
$(s+2^kw+2^{k+L}t,c)$ for a nonnegative integer $t$.
Take $L=c+2k+1$ and choose $w$ so that
$T^k(s)+3^kw\equiv0\pmod{2^L}$, possible since 3 is odd.
After $k$ steps the height is divisible by $2^L$ and the credit
is at most $c+2k$. The next $L$ steps each spend one, contradicting
safety. Here $T(0)=0$ is allowed for the prefix calculation, and
the full height is positive by the final digit condition.
