# Deleting marked terms from a dyadic obstruction

Let a rational identity for ordinary 3×3 matrix multiplication have r ≤ 22 nonzero products. Use the [seven-term obstruction](seven-term-obstruction.md). A set of labels is called feasible here if there are vertex bases over some finite extension of Q₂ in which all its marked tensors have integral entries. The restriction-of-norms and rational-apartment arguments in that proof show that feasibility is equivalent to a common point in the product of three Q₂ buildings. It can always be realized over a totally ramified extension with residue F₂.

**Deleting any one specified label leaves an infeasible family.** Suppose all products except one were integral in a common model. The target in the chosen physical bases is the standard integral matrix-unit tensor. The missing tensor is the target minus the sum of all other terms, so it too is integral. Feasibility of the full family would contradict the binary rank bound. This argument is valid even if the initial extension has a larger residue field, by the equivalence just stated. Helly therefore finds a subset of at most seven labels **avoiding the specified label**, with a balanced negative certificate of at most 13 coefficients on that subset. No one label meets every minimal infeasible subset.

For a minimal infeasible set J and i in J, choose a model integralizing J minus i. Such a model exists by minimality. Modulo the lattice of integral tensors, the sum of all products outside J is exactly the negative of the class of product i. That class is nonzero because J is infeasible. In particular outside J at least one product has a pole in every such model. If r=22 and J has seven labels, the fifteen complementary products must cancel the entire class of the omitted term. The argument does not assume that those fifteen can themselves be made simultaneously integral.

## The case of deleting two labels

There are two possibilities.

1. For **every** pair of omitted labels, the remaining family is infeasible. Then for every specified pair there is a negative certificate avoiding both labels, with at most seven labels and at most 13 coefficients.
2. Some pair can be omitted to obtain a feasible family. Then necessarily r=22, and over F₂ the multiplication tensor has a decomposition into twenty nonzero simple products and a three-term tensor with the form

       a′ ⊗ b ⊗ c + a ⊗ b′ ⊗ c + a ⊗ b ⊗ c′.

   Each of (a,a′), (b,b′), (c,c′) is linearly independent. The displayed three-term tensor has binary rank exactly three. Together with the other twenty terms it gives an optimal binary 23-product formula with a distinguished subsum of dual-number type.

To prove the second alternative, realize feasibility of the remaining terms over a totally ramified dyadic extension with uniformizer π and residue F₂. By the one-deletion result **both** omitted simple tensors are nonintegral. Their sum is integral by the tensor equality. They have the same pole order h>0, since the term with smaller minimum valuation could otherwise have no cancellation in an entry realizing that minimum. Multiply both by π^h to get primitive simple tensors with equal leading residues up to sign.

Put d=π^h and absorb the sign of one term into a factor. Since their difference is entrywise divisible by d, select a triple of pivot coordinates with nonzero residue. On each simple tensor normalize its first two pivot factors to one using units, absorbing those units into its third factor. The third pivot is a unit. Comparing the tensor entries with two fixed pivots gives factorwise congruences modulo d. In these normalizations the integral pair sum is the divided difference of

    (a+d a′) ⊗ (b+d b′) ⊗ (c+d c′)  and  a ⊗ b ⊗ c.

Its residue has precisely the displayed tangent form. Each of the r−2 integral terms separately reduces to zero or a simple tensor, so the binary target has rank at most (r−2)+3 = r+1. Tomar's rank 23 and r≤22 force r=22, all twenty other residues nonzero and the tangent residue to have rank three. If any primed vector were proportional to its unprimed partner, two ordinary products would suffice for that tangent residue by collecting terms. This proves transversality on all three axes. [Tomar, Theorem 1.1](https://arxiv.org/abs/2610.11823v3)

Any feasible pair or triple deletion determines a unique ordinary dyadic lattice triple. Consequently distinct feasible deletion pairs are disjoint. [Unramified uniqueness and the matching bound](unique-deletion-lattice.md)

### Which binary tangent directions can the twenty terms complete?

In the second alternative denote the repeated factor on the first axis by a and its transverse partner by a′. Projecting the first axis modulo ⟨a⟩ turns the tangent tensor into the one product ā′⊗b⊗c. The other twenty terms therefore give a point-quotient formula of length at most 21 with one distinguished product. Every binary point quotient of matrix multiplication has rank at least 21. Hence this formula is optimal, all twenty other products survive the projection, and none of their first factors equals a. The point-quotient statement holds on all three axes, with the *same* twenty products. [Tomar, Theorem 3.1 and proof of Corollary 3.2](https://arxiv.org/html/2610.11823v3#S3.SS2)

Projecting modulo the plane L=⟨a,a′⟩ instead kills the entire tangent tensor. Consequently the rank of the quotient by L is at most 20. In Tomar's certified table the following plane representatives have lower bound 21. The integer codes use row-major binary matrix entries, the first entry being the low bit. Left and right changes of basis and transposition preserve each exclusion. [Tomar, Proposition 3.3 and Table 1](https://arxiv.org/html/2610.11823v3#S3.SS3) · [Fixed class table](https://github.com/tejasvi/rank333-f2/blob/ecc17abf9983c6b3f94d538a0374131e548f548a/lean/RT/K3eD_Cls.lean) · [Table decoding](https://github.com/tejasvi/rank333-f2/blob/ecc17abf9983c6b3f94d538a0374131e548f548a/lean/RT/Defs.lean)

| Tomar class | Three nonzero matrices | Their ranks | Distinguishing property |
|---|---|---|---|
| 485 | 10, 20, 30 | 2, 2, 2 | Common left kernel of dimension one, zero common right kernel |
| 487 | 10, 84, 94 | 2, 3, 3 | Ratio of the two invertible matrices has order four |
| 490 | 10, 275, 281 | 2, 3, 3 | Ratio of the two invertible matrices has order three |

These are two coordinate-free restrictions on **each** of the three tangent planes.

* A plane cannot have two invertible matrices and a third of rank two. Normalize one invertible matrix to I and write the other as G. Then I+G has nullity one. The rational canonical form of G over F₂ is either a single unipotent Jordan block of size three, or the direct sum of the identity on a line and a companion matrix for t²+t+1. These have orders four and three respectively. Thus the two listed orbits exhaust the possibilities.
* A plane of three rank-two matrices cannot have a common right kernel but no common left kernel, or vice versa. To verify orbit uniqueness, transpose if necessary and view A,B,A+B as surjections F₂³→F₂² with zero common kernel. Their three kernel lines are pairwise distinct. Let u,v,w be their respective nonzero vectors. If w=u+v, then Av=Bu=p≠0. On a vector z outside ⟨u,v⟩, both Az and Bz lie outside ⟨p⟩. Their sum is in ⟨p⟩ since the field is binary, giving rank at most one for A+B. Thus u,v,w form a basis. In this basis, Av, Bu and Aw=Bw must be pairwise distinct nonzero vectors of F₂² by the three surjectivity assumptions. This determines the pair up to bases and gives class 485 or its transpose.

For any tangent plane with quotient rank exactly 20, the same projection argument shows that all twenty remaining first factors must lie outside the plane. In class 479, at most twelve of those twenty cosets can contain a rank-one matrix. The transverse-slice test excludes all 540 representatives with at least thirteen such cosets. [Tangent lifting criterion and replay](tangent-quotient-lift.md) No height, pole-order or atomic-grid condition enters these binary completion restrictions.

For every such binary formula and each pair of axes, the ordinary pair matrices stay linearly independent after quotienting by the four-dimensional tangent block. The ordinary matrix ranks sum to at least 22 on every axis. [Pair-span disjointness](tangent-span-disjoint.md) · [Ordinary rank bounds](cubic-ordinary-rank.md)

A binary 23-product formula with such a distinguished triple is a necessary condition for the second alternative. A choice of integral lifts must additionally satisfy all 729 rational matrix-unit identities for the complete formula.

`DeletingPoles.lean` checks completion of the single omitted summand in an arbitrary additive subgroup, and the complementary class equality. The DVR divided difference, specialized tangent identity and transverse-factor implication are checked in `DyadicPair.lean` as `chart_of_normalized_pair`, `residue_chart` and `all_transverse`. The building, Helly, binary rank invocation and the full assembly are written mathematical arguments.
