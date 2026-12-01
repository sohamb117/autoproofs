# Product ranks under repeated removal of cheap rows and columns

Let \(M\) be a Boolean communication matrix of ordinary real rank \(r\), let \(S=1-2M\), and write \(R_j(S)\) for the real rank of the matrix of all ordered \(j\)-fold products of rows. Choose integers \(K,L\ge1\), \(b\ge3\), \(T\ge0\), and \(d\) with \(2^d\ge r+1\). Set
\[
 B=4\left[d+2L\bigl(L+K(L+1)\bigr)d+b+
             \left\lceil\log_2(2T+1)\right\rceil\right]+1.
\]

If the deterministic cost of \(M\) exceeds \(B\), there is a **single rectangular restriction** \(N\) with both properties below. Write \(A=1-2N\).

1. For every \(1\le j\le L\), both \(R_{j+1}(A)>K R_j(A)\) and \(R_{j+1}(A^\top)>K R_j(A^\top)\).
2. Starting from \(N\), take **any sequence of up to \(T\) rounds**. In each round discard a set of rows and a set of columns. Each discarded row slab must have a deterministic protocol costing at most \(b\) on all current columns, and the discarded column slab must have one on all current rows. The remaining matrix still costs more than \(b\) bits. Its ordinary Boolean rank equals that of \(N\), and the row- and column-product ranks of its sign table agree exactly with those of \(A\) in every degree from \(1\) to \(L+1\).

The removed sets may exploit the current rectangle and all previous choices. Taking \(T\) quasipolynomial in \(r\) incurs a polylogarithmic communication overhead. [Protocol and universal quantifiers](PersistentMomentCore.lean) · [Equality of all tested ranks](HybridWeightRigidity.lean)

## How the protocol uses a sequence of removals

The positive direction constructs a protocol when each rectangle can finish within \(b\) bits, has a slow product-rank level on either side, or admits a sequence of at most \(T\) removals whose endpoint is cheap or has a strictly smaller positive weight. The weight is
\[
 (\operatorname{rank}_{\mathbb R}N+1)
 \prod_{C\in(A,A^\top)}
 \prod_{j=1}^L \max\{1,R_j(C)R_{j+1}(C)^K\}.
\]
Here the outer product counts both orientations even when their values agree. For a slow level, one actual row-disagreement or column-disagreement bit gives two children whose weights sum to at most the parent's. A sequence of \(t\) removals has only one continuing child and adds at most \(2t\,2^b\) terminal leaves. One unit of lost weight can therefore pay for a complete sequence when the leaf allowance per unit is \((2T+1)2^b\). Balancing the tree gives the displayed communication bound. All recorded ranks are monotone under restriction. On nonempty rectangles every factor is positive, so equality of the weights forces equality of each recorded rank. [Weight and queries](HybridMomentWeight.lean) · [Counting leaves](BatchMassProtocol.lean)

One source of admissible removals is a pair of rank-sized Boolean dictionaries. Remove all rows and columns using at most \(k\) coefficients in their respective dictionaries, with \(k(\lceil\log_2(r+1)\rceil+1)+1\le b\). The cheap slab protocols follow from counting the distinct Boolean vectors in each support subspace. A dictionary constructed from actual independent columns gives each selected basis column its own unit coefficient vector, and the same holds for rows. With \(k\ge1\), each such round can remove a whole row basis and a whole column basis. [Sparse slab protocol](LocalCubePeeling.lean) · [Actual bases](SparseDictionaryBasis.lean) · [Successive basis removals](PersistentDictionaryCuts.lean) · [Alternating a single such cut with product-rank tests](MixedStructuralProtocol.lean)

## Hamming distance and realized agreement patterns

Put \(m=T2^{b-1}\). The witness survives arbitrary deletion of labels belonging to up to \(m\) distinct full row profiles and \(m\) distinct full column profiles simultaneously. Profiles are measured on the whole witness rectangle. Deleted and retained labels may share a profile. In each round, the appropriate player can name one of at most \(2^{b-1}\) profiles, and the other player can announce the output bit. As a consequence, in each tested degree and each orientation, every nonzero vector in the real span of the product rows is nonzero on more than \(m\) distinct full profiles. Otherwise deleting its support would preserve the product rank while killing a nonzero vector in its row space. [Arbitrary label deletions](ArbitraryDeletionPath.lean) · [Arbitrary profile deletions](ProfileDeletionPath.lean) · [Distance from rank preservation](MomentCodeDistance.lean) · [Both orientations on the same witness](PersistentProductCodes.lean)

For any \(1\le j\le L+1\), choose \(j\) pairs of rows of the witness. Each column determines whether the two signs in each pair agree. Every observed pattern of these \(j\) comparisons occurs on more than \(m\) distinct full column profiles of the witness. The same statement holds with the two players interchanged. For a specified pattern, take the product of the row sums at agreement coordinates and the row differences at disagreement coordinates. This is a degree-\(j\) product-code vector whose nonzero coordinates are exactly the columns realizing the pattern. [Pattern theorem](ProductCodePatterns.lean) · [Distance and patterns counted by full profiles](PersistentProfileCodes.lean)

The theorem leaves open whether every sufficiently hard matrix must exhibit inexpensive interaction, slow product-rank growth, or some affordable sequence that changes the measured ranks. The existence of a persistent restriction is a necessary condition for a communication lower bound above \(B\).
