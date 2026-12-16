# One quadratic sign table for every gap

Fix $N=3k+1$, $m=2^N$, $t=2k+2$, $Q=2^t$. Let $T(x)=\lceil3x/2\rceil$. For each $1\le g\le m$ let $A_g$ contain the integers $0\le u<m$ for which every one of the first $N$ input parity bits of $u$ is at most the corresponding bit of $u+g$. No trajectory starting from $g$ needs to be supplied to this test.

Label each integer $0\le v\le 2m$ with a $t$-bit vector $L(v)$. Define
$$
 H_g=\#\{L(u)\oplus L(u+g)\oplus L(0)\oplus L(g):u\in A_g\}.
$$
Here $\oplus$ is bitwise XOR. Pinning the known pair at zero just permutes the labels. Take any prime $p>2^{12N}$ and independent uniform shifts $r_j\in\mathbb F_p$. Use bit one for a quadratic nonresidue $v+r_j$ and zero otherwise, including at zero.

**Theorem.** With probability $1-O(2^{-N/3})$ one such table satisfies, simultaneously for every gap in the range,
$$
 3E_N(g)\ge N\implies H_g\le Q/4,\qquad
 3E_N(g)< N\implies H_g>.30Q .
$$
The first implication holds for every table. The second permits adversarial selection of the gap after seeing a good table. This is an asymptotic theorem. It does not certify a particular table for large $N$.

## Counting the pairs

While the input parities are ordered, the difference evolves by $T$ since its parity equals the upper bit minus the lower bit. Conversely at an even difference either lower bit works and at an odd difference only zero works. Every lower word appears once since changing the starting value by $2^i$ preserves the earlier bits and changes the value at time $i$ by $3^i$. Hence
$$
 |A_g|=2^{N-E_N(g)} .
$$
Survival at this horizon gives at most $Q/4$ pairs. A deficit gives at least $Q/2$. For the proof in the latter case retain the first $M=Q/2$ pairs ordered by $u$, independently of the random table.

## Why eight edges suffice

For a fixed gap use the unpinned edge labels $L(u)\oplus L(u+g)$. Any selection of at most eight distinct edges is a forest since each residue class modulo $g$ gives a path. Any nonempty subcollection has a vertex of odd degree. The product of the corresponding signs in one row is therefore a quadratic character of a polynomial with at most 16 distinct roots and some odd multiplicity, apart from the zero convention at at most 16 points. The roots remain distinct for distinct vertices since $p>2m$. The [Weil character bound](https://www.sciencedirect.com/science/article/pii/S1071579708000816/pdf#page=3) bounds each nonconstant sign moment by $15/\sqrt p+16/p$ in absolute value. Fourier inversion on at most eight bits and independence of rows give total variation distance $O(t/\sqrt p)$ from independent uniform edge labels for this selection.

Let $C$ count unordered collisions among the retained edges and put $b=\binom M2/Q<Q/8$. Under independent uniform labels,
$$
 \mathbb E(C-b)^4=O(Q^2).
$$
Indeed expand into four centered equality indicators, allowing repeated pairs. In their multigraph a vertex of degree one gives expectation zero by conditioning on all other labels. Otherwise there are at most four vertices and at most two connected components. For $v$ vertices and $c$ components each term is $O(Q^{-(v-c)})$. Expanding the centered factors deletes some equalities at cost $1/Q$ each, and deleting one equality reduces the rank $v-c$ by at most one. There are $O(M^v)$ placements per graph shape, proving the estimate.

Each product involves at most eight edge labels and is bounded by one. Thus the change to actual signs costs $O(Q^8 t/\sqrt p)=O(Q^2)$ in the fourth moment. Except with probability $O(Q^{-2})$ we have $C\le 3Q/16$. The number of distinct labels is at least $M-C\ge5Q/16$. A union bound costs $mQ^{-2}=O(2^{-N/3})$. No independence between gaps is needed.

## Small primes with a fixed translation under ERH

One can instead fix $Z=2^{100(N+10)}$ and label the vertices by quadratic characters of $Z+v$. For each bit independently multiply the signs at $N$ independent primes drawn with log weights in $((N+10)^{12},2(N+10)^{12}]$, using the same zero convention. Every nonempty edge product above has a nonempty even set of odd-degree vertices. Their translated product is nonsquare by the [elementary nonsquare lemma](deterministic_shift.md), applied with base $Z-1$, offsets $v+1\le2m+1$ and at most eight pairs of offsets. The whole product has $O(N)$ bits.

Assuming [ERH for quadratic fields and the rationals](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L224-L245), the prime ideal estimate of [Grenié and Molteni, Corollary 1.2](https://sites.unimi.it/molteni/research/papers-pdf/33-molteni-Explicit_versions_of_the_prime_ideal_theorem_for_Dedekind_zeta_functions_under_GRH.pdf#page=3) gives single-prime bias $O((N\log Y+\log^2Y)/\sqrt Y)$ for $Y=(N+10)^{12}$. Indeed subtract the rational prime sum from the quadratic field prime ideal sum at both endpoints. Higher powers and degree-two terms cost $O(\sqrt Y\log^2Y)$ before normalization, the log discriminant is $O(N)$, and primes dividing the product cost $O(N)$. The total log weight is asymptotic to $Y$. The bias after multiplication is at most $2^{-6N}$ for sufficiently large $N$, as required by the same proof.

## Limits and checks

The target for seed seven would be to prove $H_7\le .30Q$ with probability at least one half for every sufficiently large candidate horizon, with an effective cutoff and a finite check. The character estimates alone say nothing about which side seven occupies. The pair count already encodes the answer. Enumerating the pairs is more expensive than following the orbit.

[The check](check_pinned_sieve.py) uses small primes outside the asymptotic guarantee. For $N=7,10$ it exhausts all gaps $1$ through $2^N$. The largest surviving and smallest failing occupancies were $(16,21)$ out of 64 and $(64,90)$ out of 256. At $N=13$ it tests two multiples of seven with the same first twelve parities. The word starting with four ones and ending with nine zeros first fails at 13 and gives 420 labels. Flipping only its final bit gives 234. The corresponding gaps are 19215 and 47887, beyond the theorem's stated range. The proof also works for gaps up to $7m$ by extending the vertex table to $8m$ for sufficiently large $N$.
