# Counting every prime at once on the run vertices

Research argument for review. I assume [Theorem A of the OpenAI truncated Vojta manuscript](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L253-L268). I have not audited that proof. The argument uses the classical [p-adic Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1) for the exceptional set. All logarithms here are binary. No GRH assumption is needed.

## Statement

Set $a=2/3$, $b=\log 3$, $\alpha=b-1$, $d_0=7$, $w_i=d_i\bmod2$, $2d_{i+1}=3d_i+w_i$. Select positive run starts $s_1<\cdots<s_k=T$. Write $q_s=d_s+w_s$, $Y_s=a^s q_s$, $r_s=v_2(q_s)$ and $e_s=s+r_s$. These are the full run lengths and ends, even for the final sample. The vertices are
$$
 0,\quad 7,\quad Y_{s_1},\ldots,Y_T.
$$
For each prime $p>3$ let $W_p$ be the maximum over spanning trees of the sum of $v_p(x-y)$ on edges, as in [the finite set bound](run_tree.md). Define
$$
 \mathcal E=\sum_{p>3}(W_p-1)_+\log p.
$$
This counts every level of a collision above the first, and also disjoint or multiple collisions at the first level with just one unit subtracted per prime. There is no size cutoff on the primes.

**For $k=2$ uniformly over every positive earlier run start $s<T$,**
$$
 \boxed{ b r_s+r_T+\mathcal E(0,7,Y_s,Y_T)\le\alpha T+o(T). } \tag{1}
$$
For fixed $k\ge2$, replace $r_s$ by $\sum_{i<k}r_{s_i}$ and use all the displayed vertices. For every $\epsilon>0$ this holds with error $\epsilon T+O_{k,\epsilon}(1)$ provided
$$
 \min_{u\ne v,\ |u|,|v|\le D}
 |(u-v)\cdot(e_{s_1},\ldots,e_{s_{k-1}})|>C \tag{2}
$$
for constants $D,C$ depending only on $k,\epsilon$. Here $u,v$ are nonnegative integer vectors and $|u|$ is their coordinate sum. No condition involves the final run end. The proof gives no usable onset.

At a first failure in the zero run starting at $T$, let $E_T=\sum_{i<T}w_i$. Necessarily
$$
 \max_{0<s<T\text{ a run start}}\{b r_s+\mathcal E(0,7,Y_s,Y_T)\}
 \le bT-3E_T+o(T), \tag{3}
$$
since $r_T\ge 1+3E_T-T$. This is a necessary condition only.

## 1. A projective height that sees all trees

For $m$ variable coordinates on $\mathbb P^{m-1}$ add the vertex 0. Write $P_B$ for the product of the $m$ edge differences of any spanning tree $B$. The height of $[1/P_B]_B$ at a rational configuration of distinct vertices is
$$
 h_{\rm tree}=\log\frac{\operatorname{lcm}_B |P_B(z)|}{\min_B |P_B(z)|} \tag{4}
$$
when using integral coordinates $z$. Indeed each coordinate can be multiplied by the lcm, giving integers of gcd one.

Let $D_0$ be the union of the edge hyperplanes, and take a smooth projective log resolution isomorphic off $D_0$, with reduced inverse image $D$. The forms
$$
 \bigwedge_{j=2}^m d\log(L_j/L_1),
$$
where $L_j$ are the edges of $B$, extend as sections of $K_X+D$. Locally each ratio is a unit times a monomial in boundary parameters. The determinant of the tree's edge matrix is $\pm1$ by leaf deletion. Consequently these forms in common projective coordinates equal, up to signs, the same projective volume numerator divided by $P_B$ (apply the linear change to the contraction of the affine volume form by the Euler field). Their projective height is (4). It is bounded above by $h_{K_X+D}+O(1)$ outside the boundary. For example, multiply the sections by generators of a sufficiently ample auxiliary bundle, extend their span to the full very ample system, and subtract the auxiliary height.

Apply Theorem A with rational points, the pullback of the hyperplane bundle as big bundle, and $S$ containing infinity, 2, 3 and the finitely many bad primes. The rational discriminant term is zero. Away from the bad primes a primitive vector with no edge zero modulo $p$ reduces in the open complement, where the resolution is an isomorphism. Thus off a fixed proper closed set
$$
 h_{\rm tree}\le \sum_{\substack{p>3\\p\mid\prod_{\rm edges} L(z)}}\log p+
 \delta h([z])+O_\delta(1). \tag{5}
$$
Here primitive coordinates suffice. Enlarging the sum by using any integral representative is harmless. The exceptional set can be taken in projective space by properness and birationality.

## 2. Evaluation on the orbit

Use $m=k+1$ with coordinates $7,Y_{s_1},\ldots,Y_T$. By [the switch identity](run_tree.md), $7<Y_s\le8$, $3\nmid q_s$ and
$$
 a^{e_s}/3\le |Y_s-Y_u|\le a^{e_s}\quad(s<u).
$$
The $e_s$ are strictly increasing. Scale by $3^T$ to obtain integral coordinates of height at most $bT+3$. In computing (4) the scaling cancels, so use the rational values for the local products. At 2 and 3 the star centered at 0 gives valuation sums $\sum_s e_s$ and $-\sum_s s$. At infinity the path from 0 to $Y_T$, back through the earlier $Y_s$ in reverse order and ending at 7 has product at most $8a^{\sum_{s<T}e_s}$. Hence
$$
 h_{\rm tree}\ge \sum_{p>3}W_p\log p+
 b\sum_{s<T}r_s+r_T-\alpha T-3.
$$
At $p>3$ the integral representative in question has an edge vanishing precisely when $W_p>0$. Subtraction in (5) gives the stated estimate with $\delta$ sufficiently small, off the exceptional set.

## 3. Removing the exceptional set

On the chart with first coordinate 7 it suffices to avoid a fixed nonzero rational polynomial in the remaining coordinates. The proof of [the interior cuts lemma, sections 2 and 3](internal_cuts.md) applies with the following exact changes.

* Use $Y_s$ in place of $U_s$. They converge to the same $K$ because $Y_s-U_s=w_s a^s$. The distance to $K$ is at most $a^{e_s}$ by the alternating switch sum. At 2 the orders are exactly $e_s$, at 3 their absolute values are $3^s\le3^{e_s}$. The differences of successive samples have real sizes between $a^{e_s}/3$ and $a^{e_s}$ and orders at 2 exactly $e_s$.
* Use $e_s$ as every time index in that proof, normalizing by $e_T$. If $K$ is transcendental, expanding in successive differences with coefficient polynomials in the last coordinate gives a unique dominant term as the minimum in (2) tends to infinity.
* For algebraic $K$ take a subsequence of alleged zeros with that minimum tending to infinity, on which every rational polynomial of bounded degree either vanishes eventually or is eventually nonzero, and the normalized times converge. In the notation of section 3 of the linked proof, the 2, 3 and infinity products of the selected monomial bases have combined log at most
$$
 [-W_++bW_- -\alpha W'_+]e_T+o(e_T).
$$
The evaluation vector contains 1, has denominators supported at 3 and has height $O_D(e_T)$. The same Subspace Theorem argument forces $W_+=W_-=W'_+$. The two weight derivations then give invariance under simultaneous translation in the coordinates of limiting weight one. Taking the top derivative leaves a nonzero relation only in earlier coordinates, subtracting $Y_T$ from those of weight one. Their orders at 2 are still exactly $e_s$, giving a unique minimum term by (2). This is impossible.

For $k=2$ the separation minimum is just $e_s$. Only finitely many fixed $s$ remain. For each such $s$ work on $\mathbb P^1$ with the four marked points $0,7,Y_s,\infty$ and variable $Y_T$. The tree forms in section 1 were top forms in dimension two, so a separate argument here is necessary. Put $c=Y_s$. The three forms $dY/(Y-u)$ for $u=0,7,c$ are log sections. Their projective height is the height of $[1/Y:1/(Y-7):1/(Y-c)]$. At $p>3$ the maximum tree valuation differs from $\max_u v_p(Y_T-u)$ by at most twice the maximum valuation of a fixed edge between $0,7,c$. Indeed, outside that fixed depth the moving point can be close to at most one anchor. More explicitly, at depth $j$ the loss of residue classes is the loss among the anchors plus one if the moving point meets any anchor. Summing gives the exact additive anchor contribution. At 2 the maximum is at least $e_T$, at 3 all three valuations equal $-T$, and the real height contribution is bounded below by $-\log 8$. Theorem A on the line now gives (1) after absorbing the fixed anchor constants and $b r_s$. Its finite exceptional set is avoided eventually since all run vertices are distinct. Taking a maximum over the finite list finishes uniformity.

## 4. What this adds

The earlier bound pays for the chosen primes in its height threshold. Here for any finite set $P$ one has
$$
 \mathcal E\ge\sum_{p\in P}W_p\log p-\sum_{p\in P}\log p
$$
and can also count the excess at all larger primes. For instance at any prime above 3 dividing two disjoint edge numerators, a unit survives even if both valuations are one. A radical of a single path can miss this. For two samples the score can alternatively be computed by stripping 2 and 3 from the lcm in (4), dividing by its radical and taking a log. All 16 trees matter in forming that lcm.

[Exact checks](check_all_tree.py) verify (4)'s arithmetic and the lower bound from section 2 on all 210 pairs of positive starts through time 39. The maximum excess was about 20.603 bits at $(7,35)$. Those computations do not check (5) or the asymptotic inequality. The gap remains a lower bound on the left of (3) when a failure is hypothesized. No claim of a solution or priority is made.
