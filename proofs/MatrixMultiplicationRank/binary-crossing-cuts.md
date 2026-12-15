# Four ordinary products cross each physical cut in a binary tangent formula

Let \(T\) be ordinary \(3\times3\) matrix multiplication over \(\mathbf F_2\). Write the matrix factors of a simple tensor as \(A:Y\to X\), \(B:Z\to Y\) and \(C:X\to Z\). At a proper nonzero subspace \(L\subset X\), a term **crosses** if \(\operatorname{im}A\not\subset L\) and \(C(L)\ne0\).

* In every 23-product expression for \(T\), at least **five** products cross each such subspace.
* If \(T\) is the sum of twenty ordinary products and a transverse tangent \(W=a'bc+ab'c+abc'\), at least **four ordinary products** cross each such subspace. Transversality means that \((a,a'),(b,b'),(c,c')\) are three independent pairs. Juxtaposition in the expression for \(W\) denotes outer product.

Both assertions hold at all three physical vertices. In the tangent case one may therefore delete any three ordinary labels and still have directed diameter at most three among the remaining ordinary labels. Indeed, a surviving term crossing a proper reached image span enlarges that span in one step. Two enlargements from any nonzero starting image reach the full three-space, which detects every target. For a general length-23 formula the same conclusion holds after any four deletions. [Reachability lemma](ReachableImages.lean)

## Five crossings in a length-23 formula

It suffices to prove both bounds at a line in \(X\). Transposing and reversing the triangle takes the cut at a plane to its annihilator line and preserves crossing labels. Cycling the three factors changes the vertex.

Choose a complement to \(L\). On the crossing labels let \(u_i=\pi_{X/L} A_i\) and \(h_i=C_i|_L\), identifying \(L\) with the scalar field. Write \(n\) for the number of crossings and \(d,e\) for the respective dimensions of the spans of the \(u_i,h_i\). The off-diagonal component of the multiplication tensor vanishes, so
\[
 \sum_i u_i\otimes B_i\otimes h_i=0.
\]
Its two flattenings give \(p=\dim\langle B_i\otimes h_i\rangle\le n-d\) and \(q=\dim\langle u_i\otimes B_i\rangle\le n-e\). The diagonal blocks are the singleton rectangle of rank 9 and the large rectangle of rank 15. Their crossing contributions use at most \(p,q\) products, respectively, by choosing bases from the indicated simple pairs. Each noncrossing term serves at most one of the two rectangles. Consequently
\[
 24\le 23-n+p+q\le 23+n-d-e.
\]
Quotienting the first factor of the large rectangle by the span of the \(u_i\) kills all its crossings. If the resulting rank is \(R\), then \(23\ge n+(9-p)+R\ge 9+d+R\). For \(d=0\), \(R=15\). For \(d=1\), \(R\ge14\) because the only binary point-quotient classes on this six-dimensional factor are 248 and 249. Thus \(d\ge2\); since a crossing exists, \(e\ge1\). [Diagonal compression](independent-cuts.md) · [Binary rectangular bound](https://arxiv.org/pdf/2603.07280) · [Point-quotient classes](ThreePoleRectangles.lean)

If \(n\le4\) then equality forces \(n=4,d=2,e=1,p=2,q=3\). All four \(h_i\) equal the same nonzero binary vector. The four pairs \(u_i\otimes B_i\) sum to zero and span three dimensions, so any three are a basis. Two of the four \(u_i\) coincide because a binary two-space has just three nonzero directions. Choose three pairs including these two. Compression gives a 15-product large rectangle by the equality in the combined count. Quotienting by the repeated first direction kills both chosen terms and leaves at most 13 products, contradicting 14. This proves the first assertion. [Circuit and explicit refactor](BinaryCrossingCircuit.lean)

## When exactly five products cross a line

The five restricted last factors \(h_i\) must coincide. Moreover, there are only two possible dimension patterns.

| \((d,e,p,q)\) | First-factor directions at the cut | Middle-factor space |
|---|---|---|
| \((2,1,3,4)\) | Three directions of multiplicities \(2,2,1\) | Three-dimensional |
| \((3,1,2,4)\) | Five distinct directions | Three nonzero directions of multiplicities \(2,2,1\) |

Indeed \(d+e\le4\) and \(d\ge2\). If \(d=e=2\), both rectangles are optimal and \(p=q=3\). Two independent pairs \(u_i\otimes B_i\) with the same \(u_i\) could be retained together in a basis for the large rectangle, violating the 14-product point bound. Each of the three possible first directions therefore has at most one distinct pair. Since \(q=3\), exactly three distinct independent pairs occur. Their off-diagonal relation requires the sum of the nonzero \(h_i\) in *each* group to vanish. Hence each needs at least two labels, exceeding five.

This gives \(e=1\) and the common last factor. If a first direction occurs \(m\) times, quotient the large rectangle by that point. At most \(9+p\) noncrossing terms can serve it. The remaining \(5-m\) crossing pairs sum to zero, so their contribution can use at most \(4-m\) products. Here \(m<5\) since \(d\ge2\). The point quotient rank bound gives \(m\le p-1\).

For \(d=2\), pigeonholing gives \(m\ge2\) for some direction, so \(p=3\) and multiplicities are \(2,2,1\). We have \(3\le q\le4\). If \(q=3\) then the large rectangle is optimal. At least four distinct pairs occur: three independent pairs could sum to zero with multiplicity only if every multiplicity were even, whereas five labels occur. Two distinct pairs thus share a first direction and may be retained together, again contradicting the point bound. For \(d=3\), the budgets give \(p=2,q=4\), and \(m\le1\) makes the five first factors distinct. Group them by the three nonzero middle directions in their two-space. The off-diagonal relation says the three group sums of first factors are equal. An empty group would force at least three labels in each nonempty group because the first factors are distinct and nonzero, with at least two groups needed to span the middle two-space. Two singleton groups would have different sums. The only remaining group sizes are \(2,2,1\).

## Four ordinary crossings in a tangent formula

Write \(v=\pi a,\ u=\pi a',\ h=c|_L,\ k=c'|_L\) and \(P_B=\langle b,b'\rangle\). The off-diagonal tangent is \(ubh+vb'h+vbk\). A change of tangent representatives may add base factors to any two of \(a',b',c'\) simultaneously because the extra copies of \(abc\) cancel. In particular one can set a projected dependent displacement to zero while preserving the full tensor.

If \(v=0\) or \(h=0\), at most one tangent term crosses and the five-crossing result suffices. If both base restrictions are nonzero but both endpoint pairs are dependent, set \(u=k=0\) by adjusting their representatives and compensate for the parity of the changes at \(b'\). Again at most one tangent term crosses.

If both endpoint pairs are independent, the off-diagonal tangent has rank three. Indeed the middle-axis slice plane has only one nonzero rank-one element: in the endpoint bases its slices are \(E_{00}\) and \(E_{10}+E_{01}\). A two-product expression would span this plane by two simple matrices. If only three ordinary products cross, they form a minimal decomposition of this tangent. Their paired endpoint vectors are then independent, since a linear dependence would remove a term. Contracting against their dual functionals shows that each ordinary middle factor of the three lies in \(P_B\). Quotienting the original target by \(P_B\) on its middle axis kills both the tangent and these three ordinary products. The resulting rank is at most 17, whereas every binary plane quotient has rank at least 18. The same off-diagonal rank excludes fewer than three ordinary crossings. [Plane-quotient lower bounds, §3](https://arxiv.org/html/2610.11823v3#S3)

It remains to consider exactly one dependent endpoint pair, with both base restrictions nonzero. Gauge its displacement to zero. There are two tangent crossings, so at least three ordinary ones. Suppose there are precisely three. The off-diagonal tensor has middle support \(P_B\), of dimension two. At least one of the three ordinary middle factors lies outside \(P_B\), by the same plane-quotient bound. Their span contains \(P_B\), hence they are independent. Contract their equality to the off-diagonal tangent against the three dual functionals. This puts all three ordinary endpoint pairs in the two-dimensional endpoint-pair support of that tangent.

If the projected first factors are dependent, this support has a common first factor \(v\). All five crossing first factors then equal \(v\), contradicting \(d\ge2\). In the remaining case we have \(k=0\) and independent \(u,v\). The restricted last factor of each of the five crossings is the same vector \(h\), and their first directions lie in the plane \(\langle u,v\rangle\). All five middle factors span exactly three dimensions, since the three ordinary ones are independent and span \(P_B\) along with one more dimension. Hence \(p=3\). The singleton rectangle needs at least six noncrossing terms. Of the eighteen noncrossing terms, at most twelve can serve the large rectangle. One of those eighteen is the third tangent term \(abc'\) with projected first factor \(v\). It cannot serve the singleton rectangle since \(k=0\). Thus at most eleven *other* noncrossing terms can serve the large rectangle.

For any point quotient on its first axis, the five crossing pair matrices still sum to zero, because their last restrictions were equal. One surviving tangent pair may therefore be expressed as a sum of the other surviving pairs; their large-block contribution uses at most as many products as those other pairs. We use this only when exactly one tangent pair survives.

* If an ordinary crossing has first direction \(v\), take the quotient by \(v\). The noncrossing \(abc'\) dies. At most two ordinary crossings survive, and the tangent crossing with first direction \(u\) is the sole surviving tangent crossing. Hence the point quotient has rank at most \(11+2=13\).
* If none has first direction \(v\), one of the two remaining nonzero directions, say \(s\), occurs at least twice among the three ordinary crossings. Use the tangent gauge \((a',b')\mapsto(a'+a,b'+b)\) if necessary so that the projected \(a'\) equals \(s\). Quotient by \(s\). At most one ordinary crossing survives and the tangent crossing with first direction \(v\) is the sole surviving tangent crossing. The rank is at most \(12+1=13\).

Both are point quotients of rank at least 14. This eliminates the three-ordinary case and proves the second assertion.

## A quotient bound for arbitrary local blocks

More generally, let \(T=H+\sum_{i=1}^m A_i B_i C_i\), with \(H\) an arbitrary local tensor. Fix a line cut, let \(k\) be the tensor rank of the off-diagonal projection of \(H\), let \(P\) be the middle-factor support of \(H\), and let \(n\) ordinary products cross. Set
\[
 U=P+\operatorname{span}\{B_i:i\text{ crosses}\}.
\]
Then
\[
 \boxed{\dim U+k\le\dim P+n,\qquad
        R(T\bmod U)\le m-n.}
\]
Indeed the crossing endpoint pairs \(u_i\otimes h_i\) span a space of dimension at least \(k\), since a basis chosen from these pairs compresses their tensor expression. The evaluation map from \((U/P)^*\) to the crossing coefficient space is injective by the definition of \(U\). Its image consists of relations among the endpoint pairs by the off-diagonal tensor identity. Rank-nullity gives the first bound. The quotient killing \(U\) annihilates \(H\) and all crossing terms, giving the second. A plane cut follows by transpose-duality. [Kernel-checked dimension bound](CrossingMiddleBudget.lean)

For a tangent with both projected endpoint pairs independent we have \(m=20,k=3,\dim P=2\). If exactly four ordinary products cross, \(U\) has dimension at most three and quotient rank at most 16. Every binary plane quotient has rank at least 18, and class 410 is the only three-space whose tabulated lower bound is at most 16. Its representative consists of the matrices supported on one physical row. Thus the nonzero matrices of \(P\) have rank one and share an image line or a row direction, the plane class 478. **Every full tangent cut with middle plane outside class 478 has at least five ordinary crossings.** [Class check](BinaryCrossingTable.lean)

For a full cubic or full square-zero block with at most nineteen ordinary products, take a cut whose two endpoint maps are injective on the corresponding local three-spaces. The off-diagonal block retains rank \(k=5\) and \(\dim P=3\). Both local tensors are multiplication of a three-dimensional commutative local algebra with two-dimensional radical, respectively \(\mathbf F_2[t]/(t^3)\) and \(\mathbf F_2[u,v]/(u,v)^2\), up to axis identification. In any formula, choose two first factors independent on the radical. Translating the unit by a radical element kills both simultaneously, and multiplication by the resulting unit still has full rank three. The explicit five-term expressions give equality. With \(n=5\), the bound above would give a quotient of rank at most 14 after killing a space of dimension at most three, whereas every such quotient has rank at least 15. With \(n=6\), it would give a quotient of rank at most 13 after killing a space of dimension at most four, whereas every such quotient has rank at least 14. Fewer than five crossings cannot supply rank five. Hence **at least seven ordinary products cross each such cut**. Smaller subspace dimensions inherit the lower bounds by extending to a three- or four-space. [Cubic identity](CubicPoleRank.lean) · [Square-zero argument](three-pole-quotients.md) · [Class check](BinaryCrossingTable.lean)

In the eighteen-ordinary full cubic case at least two ordinary products cross *every* physical cut, without an injectivity hypothesis. Express the cubic as a transverse tangent plus two simple products. At most two of the four ordinary crossings required by the tangent theorem can come from this pair. [Cubic tangent identity](CubicPoleRank.lean)

## Verification and scope

Lean 4.19 checks the pair-rank inequality and basis expansion, the zero-sum circuit and its explicit coefficient-difference refactor, the binary direction and gauge choices, the explicit two-product quotient refactor, the middle-space dimension bound, and the decoding of the rectangular point and subspace bounds. The rectangle ranks, orbit classification and quotient-rank lower bounds are external results. The movement between physical cuts, tensor projections and the displayed rank counts is proved in this note. The tangent result applies to the binary residue of a rational formula with a feasible two-label deletion. The full three-dimensional cases apply to the indicated three-pole residues. It leaves open whether any binary tangent formula exists and whether rational length 22 is possible. [Pair-rank lemmas](CrossingRanks.lean) · [Binary circuit](BinaryCrossingCircuit.lean) · [Tangent packet compression](BinaryTangentCrossing.lean) · [Pinned external table](https://github.com/tejasvi/rank333-f2/blob/ecc17abf9983c6b3f94d538a0374131e548f548a/lean/RT/K3eD_Cls.lean) · [Rational two-pole reduction](deleting-poles.md)
