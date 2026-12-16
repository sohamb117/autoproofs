# Independence of quadratic characters on the two Antihydra paths

This strengthens [the offset construction](window_rank.md) using just the two genuine paths. The hypotheses are the [reported moving binary forms theorem](https://raw.githubusercontent.com/openai/math/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L179-L188) and [reported extended RH](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L224-L245). I have not independently verified the external proofs. The finite certificates use neither hypothesis.

## Result

Write $d_0=7$, $x_0=8$, $d_{i+1}=\lceil3d_i/2\rceil$, $x_{i+1}=\lfloor3x_i/2\rfloor$. Then $x_i=d_i+1$ throughout. On $t\le i<t+h$ form the two lists
$$
 A_i=6d_i d_{i+1},\qquad B_i=6x_i x_{i+1}.
$$
Exactly one is a square at each step. If $d_i$ is odd, $B_i$ is square and $A_i=3d_i(3d_i+1)$. If $d_i$ is even, $A_i$ is square and $B_i=3x_i(3x_i-1)$. Two consecutive positive integers have nonsquare product. Call the nonsquare $C_i$.

**Independence theorem, assuming moving binary forms.** For any fixed
$$
 0<c<2\sqrt{\ln(3/2)/\ln3}=1.215\ldots,
$$
all sufficiently late windows $1\le h\le c\sqrt t$ have the following property. **Every nonempty subproduct of the $C_i$ is nonsquare.** For $c=1$ the proof only needs forms of degrees 5, 7 and 8. No growing-degree hypothesis is needed.

**Sampling theorem, assuming also extended RH.** Put $H=\lfloor c\sqrt T\rfloor$. Draw $H+\lceil10\log_2 T\rceil$ independent primes with weights $\ln p$ on $(T^6,2T^6]$. For every window starting in $[T,2T]$ of length at most $H$, write the signs $(A_i/p)$ and $(B_i/p)$ as bits, with $+1$ mapped to zero. Use primes as rows and numbers as columns. With probability $1-O_c(T^{-7/2})$ no symbol vanishes and simultaneously in all these windows
$$
 R= h,\quad R_A=e(t,h),\quad R_B=h-e(t,h),
 \qquad e(t,h)=\#\{t\le i<t+h:d_i\text{ odd}\}.
$$
Here $R$ is the joint rank over $\mathbb F_2$ and $R_A,R_B$ are the separate ranks. The result controls one common prime list over the full range. No explicit onset is asserted.

**Unconditional finite test.** For any list of primes with no zero symbols, $R_A\le e$, $R_B\le h-e$. If $R=h$, equality holds on the window and every subinterval, because the $h$ potentially nonzero columns are then independent. In particular $3R_A\ge h$ on any suffix excludes first failure at its endpoint. Any first failure must have a strictly negative change in balance $3E_n-n$ on every nonempty suffix.

## 1. A forest with one new vertex at each step

Fix $t,h$, put $D_j=2^j d_{t+j}-3^j d_t$ and $w_i=d_i\bmod2$. The intervals
$$
 I_j=[D_j/3^j,(D_j+2^j)/3^j],\qquad 0\le j\le h
$$
are nested inside $[0,1]$ since $D_{j+1}=3D_j+2^j w_{t+j}$. Each step moves just one endpoint strictly inward. The left endpoint moves for an odd $d_{t+j}$, the right for an even one. Every newly introduced endpoint differs from all previous ones. Follow the two endpoints as two paths, retaining an edge only when the endpoint moves.

Represent a vertex by its introduction time $j$ and the value $V=d_{t+j}$ for the left or $V=x_{t+j}$ for the right. Thus there are two representatives at zero and one at each later time. Its linear form is $L=3^jX+bY$ with $b=D_j$ or $D_j+2^j$, and $L(d_t,1)=2^j V$. The roots are distinct since $b/3^j$ are the distinct endpoints. A vertex with unchanged endpoint for $k$ steps has its value multiplied by $(3/2)^k$.

Take any nonempty selection of edges. Its boundary $S$ consists of the vertices of odd selected degree. Each nonempty selected component is a path, so $|S|$ is positive and even. Multiplying the selected $C_i$ cancels every internal value modulo squares, leaving exactly the product of boundary representatives times an integer power of 6, modulo squares. Indeed every unselected stationary step along an endpoint path multiplies its value by $3/2$, equal to 6 modulo squares. Consequently if the selected product is square, every prime above 3 of odd valuation at a boundary representative divides at least one other boundary representative.

## 2. Two boundary vertices are impossible

If $|S|=2$, the selection is one segment on one path. Let $i$ and $j-1$ be the first and last selected step indices in absolute time and $k=j-i$. Between them all moves on that path are selected. Include its stationary steps, which insert square factors. For that trajectory $y=d$ or $x$, the product is thus $6^k y_i y_j$ modulo squares.

If this is square, $3^k y_i$ and $2^k y_j$ have the same squarefree part. They are distinct because at least one move occurs, and their difference has magnitude below $3^k$ by telescoping. But two different positive integers with the same squarefree part differ by at least twice the square root of the smaller. Here the smaller is at least $7(3/2)^t$, whereas $k\le c\sqrt t$. This is impossible for large $t$.

## 3. Four or more boundary vertices are impossible

Write $a=\ln(3/2)$, $b=\ln 3$, $m=|S|$. Uniformly $\ln V=at+O_c(\sqrt t)$. For distinct representatives $V_i,V_j$ with $i\le j$ in relative time,
$$
 \gcd(V_i,V_j)\le 3^{j-i}.
$$
Indeed $2^{j-i}V_j-3^{j-i}V_i$ is nonzero by distinct endpoints. Its magnitude is at most $3^{j-i}$ since the later endpoint lies inside $I_i$ of length $(2/3)^i$. This works for the initial pair too. The square condition therefore gives for each boundary vertex
$$
 \ln\operatorname{sf}(V_i)\le\ln6+b\sum_{j\in S}|j-i|,
$$
where the times are counted with multiplicity, and $\operatorname{sf}$ denotes squarefree part.

Choose a fixed integer $q\ge4$ and a small $\eta>0$ with
$$
 (1-2(1+\eta)/q)a>bc^2/4,\qquad \eta<1.
$$
For $c=1$ take $q=7$, $\eta=.01$. If $m<q$, all squarefree parts have log $O_q(\sqrt t)$. Apply moving binary forms to $Y\prod_{i\in S}L_i$ at $(d_t:1)$. The form is squarefree of degree $m+1$ with log height $O_q(\sqrt t)$, since each factor has both coefficients bounded by $3^h$. Its prime count costs at most $\ln2+\ln\operatorname{rad}(\prod V_i)$ by primitive normalization. The inequality $\operatorname{rad}(V)\le\sqrt{V\operatorname{sf}(V)}$ gives
$$
 (m-1-\eta)at\le (m/2)at+O_q(\sqrt t),
$$
impossible since $m\ge4$. Constants can depend on $c,\eta$ throughout.

If $m\ge q$, take the $q$ boundary times closest to $h/2$ and let $r$ be the greatest distance among them. For any such $i$,
$$
 \sum_{j\in S}|j-i|\le h^2/4+O_q(h).
$$
To see this, charge the chosen times and the possible duplicate zero separately at cost $O_q(h)$. All others lie in $[0,h/2-r]\cup[h/2+r,h]$. Fill both exterior intervals with every integer. Up to $O(h)$ the resulting sum is the integral of $|x-i|$ there, equal to $h^2/4-r^2$ by symmetry since $i$ is between the intervals.

Apply the same moving form estimate to just those $q$ factors times $Y$. This gives
$$
 (q-1-\eta)at\le(q/2)(a+bc^2/4)t+O_q(\sqrt t),
$$
contradicting the choice of $q$. This finishes independence. The choice of central vertices is what permits the larger window.

## 4. From independence to the matrix

For each full window take any nonempty subproduct $M$ of its $H$ active numbers. By independence this is nonsquare and $\ln(4M)=O_c(T^{3/2})$. By [Grenié and Molteni, Corollary 1.2](https://sites.unimi.it/molteni/research/papers-pdf/33-molteni-Explicit_versions_of_the_prime_ideal_theorem_for_Dedekind_zeta_functions_under_GRH.pdf#page=2) the weighted mean of $(M/p)$ is $O_c(T^{-3/2}\ln T)$. The estimate and union bound are detailed in [section 3 of the offset argument](window_rank.md). Specifically, one prime is excluded anywhere with probability $O_c(T^{-4})$. Conditioned on no exclusions, the draws remain independent with the same order of character error. The probability a fixed product has all positive symbols is at most
$$
 (1/2+O_c(T^{-3/2}\ln T))^{H+\lceil10\log_2 T\rceil}
 \le (1+o(1))2^{-H}T^{-10}.
$$
Union over fewer than $2^H$ products per window and $O(T)$ windows costs $O(T^{-9})$. Adding back the excluded rows costs $O_c(T^{-7/2})$. Short windows are submatrices of full ones.

## 5. Checks and open step

Run [check_path_rank.py](check_path_rank.py) with Python 3.9 or later. It imports [check_window_rank.py](check_window_rank.py). Each certificate uses the first $h+32$ allowed primes above one million for that window. The program obtains the starting integer by exact recursion, computes symbols by modular powers, and uses integer XOR elimination. These instances are independent of the asymptotic sampling law.

| Endpoint | Length | Joint | $R_A$ | $R_B$ | Shortest suffix with $3R_A\ge h$ on that suffix |
|---:|---:|---:|---:|---:|---:|
|1,000,000|999|999|470|529|2|
|1,005,061|1000|1000|488|512|60|

Both last primes are 1,013,891. The full joint ranks certify the counts on every subinterval of both windows.

The combined count is $999\cdot1000/2+1000\cdot1001/2=1,000,000$ subintervals. The script also checks every nonempty selection of moves on all eight-bit words, totaling 65,280 selections. It verifies the endpoint differences, gcd bounds and boundary identity modulo squares outside 2 and 3. The second example includes the obstruction in [suffix_windows.md](suffix_windows.md).

The remaining step is to force enough of the independent columns to come from the $d$ path for the actual seed. In the matrix language this requires a directional bound such as $3R_A\ge h$ for some suffix of every sufficiently late candidate endpoint, together with verification up to the cutoff. Total independence alone treats the two paths symmetrically and also holds asymptotically for other fixed positive starts. No all-horizon directional bound is proved here.
