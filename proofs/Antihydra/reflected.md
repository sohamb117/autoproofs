# A first failure at seven forces short gaps between prime multipliers that first fail together

Research proof for review. The integer part is unconditional. The prime part uses [Dirichlet GRH as stated in the OpenAI repository](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L140-L196). I have not audited the formalization or checked priority. The remaining upper bound is open.

## The test

Let $T(x)=\lceil3x/2\rceil$, $d_i=T^i(7)$, $w_i=d_i\bmod2$. Use balance $3E_i-i$, where $E_i$ is the number of ones before time $i$. A first failure occurs at $N=3k+1$ with $E_N=k$. Put
$$
 Q=2^N,\qquad K=k-3,\qquad X=2^{4k+2}N^6.
$$
Take $N\ge10^6$. Compute only the prefix of 7 through the **first** $m\ge4$ with $K$ zeros on $[4,m)$. Stop searching at $4+2K$. If no such $m$ exists or an earlier failure has already occurred, $N$ cannot be the first failure. Indeed the first four bits are 1110, and more than $K$ further ones would already exceed $k$.

Use the residue
$$
 S=7^{-1}\left(-130/81+(2/3)^m(d_m+1)\right)\pmod Q .
$$
An admissible pair $(p,q)$ satisfies these conditions.

1. $p,q\equiv1\pmod{16}$, $p+q\equiv S\pmod Q$.
2. The two genuine orbits from $7p,7q$ first fail at $N$.
3. Their parity bits differ throughout $[4,m)$, and never both equal 1 throughout $[m,N)$.

**Prime implication.** If 7 first fails at $N$, then under GRH some ordinary integer $H\equiv S\pmod Q$ admits at least
$$
 \boxed{ X/(10^9 N^3 2^k) }
$$
unordered admissible representations $H=p+q$ with **both primes** in $(X/64,X)$. In particular there are four distinct such primes
$$
 p<p'<q'<q,\qquad p'-p=q-q'\le 2\cdot10^9 N^3 2^k
$$
with $(p,q)$ and $(p',q')$ admissible. One can take the same $H$ for exponentially many pairs. All gaps are between genuine prime multipliers, before any modular reduction.

Conversely **one** admissible pair of positive integers forces $E_N=k$. So ruling out the four-prime configuration for each candidate would prove survival by induction, using [the finite check](check.py). This converse uses the prior survival assumption to infer first failure at $N$ from $E_N=k$. The exact integer saturation test below can detect first failure without that assumption. No estimate on a typical sum $H$ suffices on its own.

## Why the sum is fixed

For a binary word $u$ define
$$
 r(u)=-\tfrac13\sum_{i<N}u_i(2/3)^i\pmod Q .
$$
This bijects words to starting residues by iteration and the exact 2-adic valuation at the first differing bit. Use the same linear formula for integer vectors. Write $a=2/3$. The prefix of length $j$ contributes $7-a^j d_j$ to $r(w)$. Define a binary word $t$ by copying $w$ up to time 4, complementing it on $[4,m)$ and using only zeros thereafter. Then $t$ has $k$ ones, with no requirement of survival. The geometric sum over the middle gives
$$
 7+r(t)=14-a^4(2d_4+1)+a^m(d_m+1)
 =-130/81+a^m(d_m+1),
$$
since $d_4=39$.

For an admissible pair let $u,v$ be the two input words. Then $u+v-t$ is binary. It equals $w$ through $m$ by the first and third conditions. Its residue is $7(p+q)-r(t)=7$, so it equals $w$ **everywhere**. Taking weights yields $E_N=2k-k=k$. Conversely any split $u+v=w+t$ with both first failures and the same first four bits gives admissible multiplier classes by multiplying the two inverse residues by $7^{-1}$.

## Exact multiplicity

Write $g=m-4$. If $E_N=k$, the sum $w+t$ after the common four bits has exactly $2K$ ones and otherwise zeros. Its first $g$ entries there are all one. Let $B_K$ count length-$2K$ balanced binary sequences with $K$ ones such that for every prefix of length $j$ with $i$ ones,
$$
 5+3\min(i,j-i)\ge j .
$$
Then the number of ordered admissible pairs modulo $Q$ is at most $B_K$, with equality **if and only if** 7 first fails at $N$, provided the initial prefix test passed.

Indeed, split the $2K$ ones between $u,v$ using such a balanced sequence. Until $m$ its inequalities are exactly the two survival conditions, with balance 5 at time 4. After $m$ they are necessary since the actual time elapsed is at least the number of ones allocated. In case of first failure they are sufficient as well. For $m\le j<N$ each word has at least $k-(k-E_j)=E_j$ ones so far, since there are only $k-E_j$ remaining ones available across both. At $N$ both hit balance $-1$.

For strictness if $E_N=k$ but seven failed between $m$ and $N$, assign the first $2(g-K)$ available ones alternately and the remainder of the first $g$ to the second word. Here $K\le g\le2K$. This leaves counts $g-K,K$ after the shared prefix. The alternating part is safe, and the smaller count is safe at the end of the middle since $3+g-K=E_m$. Assign every remaining one to the first word. In compressed time the smaller count only increases to $K$ with each step, so this sequence belongs to $B_K$. In actual time the first word has exactly $E_j$ ones at every $j\ge m$, hence fails too early. This loses at least one sequence.

For a simple lower bound,
$$
 B_K\ge(1-4\phi^{-6})\binom{2K}K>\tfrac34\binom{2K}K,
 \qquad \phi=(1+\sqrt5)/2.
$$
Before conditioning on balance, fair independent choices starting at height 6 hit zero with probability at most $\phi^{-6}$ by the martingale $\phi^{-\mathrm{height}}$ for increments $2,-1$. The event of a hit for the first word decreases when bits are changed to ones. Its conditional probability given exactly $K$ ones is at most twice its unconditional probability, by monotonicity under a random permutation coupling and $\Pr(\#1\le K)\ge1/2$. Apply the same argument to the complement. Thus, at a first failure, the number $M$ of admissible first coordinates satisfies
$$
 M=B_K\ge Q^{2/3}/(512N).
$$
Here $\binom{2K}K\ge4^K/(2K+1)$, each first coordinate determines the second by reflection, and there is no fixed point since the middle parities differ. Removing multiplier one and its partner costs at most two residues. Taking representatives in $[1,Q)$ leaves at most two ordinary sums. At least $(M-2)/4$ smaller members of distinct pairs have the same sum. Sorting them already gives genuine integer gaps at most $Q/((M-2)/4-1)$.

## Lifting many reflected pairs to primes

Use the smoothing in [section 2 of the pair estimate](shifted_pairs.md). Assign primes the weight
$$
 L(p)=\frac{\ln p}{\sqrt p}\max(0,\min(\ln(X/p),\ln(64p/X))).
$$
Write $W$ for total weight. The estimates needed are
$$
 W>\sqrt X/10,\quad
 \left|\sum_p L(p)\chi(p)\right|\le100N\qquad(\chi\ne1\bmod Q).
$$
The elementary prime weight lower bound in that section applies for every $X\ge10^{144}$. The smoothed explicit formula there bounds the contribution from nontrivial zeros by $16(\tfrac12\ln Q+2)/(3/2)$ under GRH, with trivial zeros contributing less than one. **The prime powers need a revised bound** because $X$ here is exponential. For squares use $17\vartheta(\sqrt X)/\sqrt X\le51$. For exponents at least three use $51(\log_2 X)X^{-1/6}<1$, summing over exponents and using $\vartheta(y)\le3y$. This gives the claimed bound for all nonprincipal characters, including those of smaller conductor.

Let $W_c$ denote the prime weight in odd class $c$ modulo $Q$. Orthogonality gives
$$
 \sum_{c\ {\rm odd}}|W_c-W/\varphi(Q)|^2\le10^4 N^2 .
$$
The number of classes with weight less than half the mean is at most $10^6 N^2Q^2/X<M/4$, since $X\ge Q^{4/3}N^6$ and $N\ge10^6$. Each good class contains at least $X/(200QN)$ primes by $L(p)\le17\ln X/\sqrt X$ and $\ln X<N$. At least $M/2$ ordered residue pairs have both ends good. Each such pair therefore lifts to at least $(X/(200QN))^2$ ordered prime pairs. There are at most $3X/Q$ possible ordinary sums. After choosing one sum and dropping order we retain at least
$$
 \frac{M X}{480000 Q N^2}
$$
prime pairs. Using the lower bound on $M$ and $Q^{1/3}<2\cdot2^k$ gives more than $X/(10^9N^3 2^k)$ pairs. Sorting smaller members gives the short gap assertion since the number is greater than two. No binary Goldbach estimate for a prescribed integer has been assumed.

## Finite checks and limitation

[check_reflected.py](check_reflected.py) exhausts all multiplier classes $1\bmod16$ at $N=13,16,19$, varying the target within those same classes and using the unsimplified prefix sum. It computes the genuine first-hit set independently by iteration. The saturated counts are respectively 2, 6 and 20. For example at $N=19$ there are 182 saturated targets, 37 with positive smaller counts and 21,285 with zero after the prefix filter. These tests check the integer argument only.

Although the multipliers are genuine, the reflected parity condition enforces a binary residual. Removing that condition would require a separate estimate on the additional representations. A bound for the actual reflected prime sums, or even an upper bound for the unrestricted number of first-failing prime pairs at each specified sum below the displayed threshold, remains open.

For a positive control the same script uses target multiplier 881 at $N=16$ and finds seven prime pairs for $H=2815410$. For example $773393+2042017=793633+2021777=2815410$. The script checks primality by trial division and first failure by iteration. The target and the scale here differ from the large-horizon theorem.
