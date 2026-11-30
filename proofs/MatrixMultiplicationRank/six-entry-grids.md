# The six-entry transition matrices of three atomic test bases

Consider three cyclic bases of atomic tests for ordinary 3×3 matrix multiplication, with transition matrices X, Y and Z as in the [three-axis obstruction](atomic-grid.md). Suppose each matrix has six nonzero entries. Independent permutations of the three test bases leave only **two support patterns**. One has a lower-triangular matrix on every axis, and the other has zero diagonal and six nonzero off-diagonal entries on every axis.

The triangular case reduces exactly to the rank of an explicit six-parameter tensor of format 6×6×6. At length at most 22 that tensor must have rank at most ten. Over the binary field every specialization has rank at least eleven. In particular a rational triangular scheme cannot have good reduction modulo two in the normalization below.

## Exhausting the support patterns

A three-by-three matrix with six nonzero entries has 84 possible masks, of which 78 have a perfect matching and thus allow invertibility. Up to independent row and column permutations the 78 masks have four representatives. For each representative X and each of the 78² choices of Y and Z, the following two necessary conditions are tested.

* Join the indices (j,k,l) whenever XₖⱼYₗₖZⱼₗ≠0. A pair of indices belongs to at most one such triangle. This is the uniqueness of the term in a pairwise atomic intersection.
* At each individual index, count all incident edges in the two adjacent transition matrices and subtract the number of triangles at that index. This counts the distinct terms already used by pairwise overlaps at the atom, so it is at most three.

The exact replay enumerates these masks and compares the accepted set to the union of the independent-permutation orbits of the triangular and zero-diagonal triples. Restoring all labelings gives 216 triples in the triangular orbit and 36 in the zero-diagonal orbit. These are possible incidence patterns; their survival of this check alone does not produce an algorithm. [Exhaustive check](replays/atomic-grid/six_patterns.py)

In the triangular case the only triangle indices are (j,j,j). The three atomic families occupy twelve distinct terms: three shared by all three families and nine shared by exactly two. Every one of the twelve has three rank-one matrix factors. In the zero-diagonal case the triangles are the six permutations of the three indices. The families occupy fifteen terms: six shared by all three and nine belonging to only one family. At length 22 the remaining seven terms in this second case vanish on all nine atomic tests.

## Reconstructing every triangular term

Use the vectors of each test family as coordinate vectors on its physical three-space. Rescale the row and column lines in each transition to make its diagonal and its two adjacent subdiagonal entries one. Each transition then has the form

    M(s) = [[1,0,0], [1,1,0], [s,1,1]],     s ≠ 0.

These scalings can be chosen independently at the three physical spaces, since the two endpoints of a rank-one test have independent projective scalings.

Fix an atom with index j in {0,1,2} and consider the intermediate space of its three-term perfect pairing. Write its three intermediate columns as a basis and its three paired rows as the dual basis, absorbing nonzero scalars in the other factors. The transitions prescribe the coordinate columns eₖ for k≥j and the rows M(s)ₖ for k≤j. The k=j requirements agree because the diagonal entry equals one. After scaling the columns with k<j, their evaluations under the rows with k≤j give the corresponding coordinate columns. The three column-basis matrices, in order of j, are thus

    B₀ = I,      B₁ = [[1,0,0], [−1,1,0], [f,0,1]],      B₂ = M(s)⁻¹.

The sole free scalar f occurs in the third coordinate of the first column at j=1. For j=0 all columns were prescribed; for j=2 all dual rows were prescribed. Denote row k of the inverse of Bⱼ by αₖ and column k of Bⱼ by bₖ, including the space and atom index when needed. This construction gives one scalar f per physical space. Lean checks that the bases and duals multiply to the identity, with every prescribed row and column in place. [Basis identities](AtomicFlags.lean)

For example, a joint Cʲ,Aᵏ term with k>j has three matrices, in cyclic coefficient order,

    xⱼ αₖ^(Y,j),      yₖ σⱼ,      bⱼ^(Z,k) ξₖ,

and scalar 1/Xₖⱼ. On Cʲ the last matrix evaluates to Xₖⱼ, since σⱼ(bⱼ^(Z,k))=1. On Aᵏ the first matrix evaluates to Xₖⱼ because αₖ^(Y,j)(yₖ)=1. Thus the weight supplies the same normalized basis term on both tests. Cycle the formula to obtain the six other double intersections. At the three common intersections use the matrices xⱼνⱼ, yⱼσⱼ and zⱼξⱼ with weight one.

Subtract these twelve terms from the physical multiplication tensor. Use the nine test-coordinate inputs yₚξ_q, zᵣν_s and xᵤσᵥ on the three respective axes. Whenever a coordinate is diagonal on any axis, its physical test slice has been recovered in full, so the residual is zero. Exactly 216 entries remain, using only the six off-diagonal inputs on each axis. The replay constructs the twelve terms symbolically and checks all 513 boundary identities. Its `--residual` option prints all 216 remaining entries. [Symbolic replay](replays/atomic-grid/triangular.py)

Conversely, any decomposition of this residual extends to a decomposition of the square tensor: extend every residual coefficient functional by zero on the three diagonal test coordinates and adjoin the twelve reconstructed terms. Thus the triangular case over a field with the displayed test bases is equivalent to finding nonzero transition parameters x,y,z, shear parameters f,g,h, and a rank-at-most-ten decomposition of the residual over that field.

## The binary obstruction

Over F₂ the three nonzero transition parameters all equal one, leaving eight shear choices. Cyclic permutation leaves four cases. For a putative ten-term residual, let nₐ be the multiplicity of each nonzero binary first-factor covector a in a six-space. A shorter formula can be padded by zero terms with arbitrary nonzero first factors. Hence the counts are nonnegative integers with sum ten. The first axis here can be any one of the three cyclic axes.

For a subspace U of physical inputs, all terms with a annihilating U disappear on restriction. A verified lower bound L(U) for that restriction therefore implies

    Σ_{a annihilating U} nₐ ≤ 10 − L(U).

The replay uses three lower bounds. The two unconstrained flattenings give ordinary matrix ranks. Summing the matrix ranks of all slices at u∈U gives a lower bound after division by 2^(dim U−1) and rounding up: a nonzero binary linear form is nonzero at exactly half the inputs, and a simple tensor contributes at most one to the matrix rank there. Finally the first Koszul flattening on three parameters or the second on five gives a rank bound after division by 2 or 6, respectively, and rounding up. These are the ranks of exterior multiplication by a nonzero vector. Every matrix rank in this calculation is recomputed over F₂ by binary Gaussian elimination.

A finite integer certificate rules out the multiplicities. An internal node splits on nₐ≤k versus nₐ≥k+1. At a leaf, nonnegative integer multipliers combine the restriction inequalities and the chosen branches. Every resulting count coefficient is at least a positive integer D, and the right-hand side is less than 10D. This contradicts the sum of the counts. Lean proves this weighted inequality rule for arbitrary finite sets and signed branch rows. [General certificate rule](AtomicFlags.lean)

| Shears | Restriction bounds checked | Integer leaves |
| --- | ---: | ---: |
| 000 | 310 | 22 |
| 001 | 109 | 4 |
| 011 | 48 | 1 |
| 111 | 36 | 1 |

The replay checks all 503 restriction bounds, all 28 leaves, and the cyclic equivalences entrywise. It requires Python and SymPy; it uses no optimization solver. Run `python proofs/MatrixMultiplicationRank/replays/atomic-grid/binary_check.py` from the repository root. [Verifier](replays/atomic-grid/binary_check.py) · [Integer certificates](replays/atomic-grid/binary-covers.json)

This also excludes every rational triangular completion whose twenty-two individual rank-one summands are all integral at two in the normalized index bases. To see why the atomic parameters would have good reduction, use the common term at j=2. Each factor has a pivot entry one, so varying one coordinate and keeping the other two pivots shows x,y,z are integral at two. The double term (j,k)=(0,2) on each cyclic axis has a full tensor entry 1/x, 1/y or 1/z by taking the pivots of its three unscaled factors. Hence each transition parameter is a unit. The (0,1) terms expose the three shear coefficients themselves in a single tensor entry with unit weight. They too are integral. The ten other integral tensor summands remain integral on restriction to the off-diagonal test coordinates. Each can be reduced as a simple tensor: redistribute powers of two among its factors to make them integral, using the nonnegative sum of their entrywise minimum valuations. The reduction would contradict the binary certificate. Thus in these normalized bases at least one individual summand of any rational triangular completion must have an entry with even denominator. The rational rank of the residual when denominators obstruct reduction, the zero-diagonal orbit, and the unrestricted 22-product question remain open. The orbit enumeration, symbolic reconstruction and concrete binary certificate are checked by the exact Python replays. Lean 4.19 verifies the basis identities, slice recovery for those bases and the general weighted-cover implication.
