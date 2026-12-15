# Seven marked products witness failure of dyadic reduction

**Theorem.** In every rational formula of length r ≤ 22 for ordinary 3×3 matrix multiplication, there is a nonempty subset of at most seven marked products that cannot simultaneously acquire integral tensor coordinates in any three vertex bases over any finite extension of Q₂. There is a balanced mixed-word certificate of this obstruction using only the labels of that subset, at most 13 distinct characteristic coefficients, and at most nine triples in each word. Relative to the [unrestricted-list criterion](balanced-cycles.md), the labels needed for a single obstruction drop from 22 to seven.

## The seven labels

Write a nonzero marked tensor as Aᵢ ⊗ Bᵢ ⊗ Cᵢ with maps Y → X, Z → Y, X → Z respectively. For each of the three spaces over Q₂, use the reduced Bruhat–Tits building of PGL₃. Its points are homothety classes of ultrametric norms on the space. A basis defines a two-dimensional apartment of diagonal norms, modulo a common shift in their log weights. Any two points lie in a common apartment. The standard Euclidean building metric is CAT(0), with apartment segments as geodesics. Each building is a locally finite simplicial complex of dimension two. Their product, equipped with its Euclidean product metric, is uniquely geodesic and has compact topological dimension six. [Rémy, Thuillier and Werner, *Bruhat–Tits buildings and analytic geometry*, §§1.1–1.2](https://arxiv.org/abs/1110.1362) · [Haettel, *Injective metrics on buildings and symmetric spaces*, §3.1](https://doi.org/10.1112/blms.12694)

Define Hᵢ in this product by the operator norm condition

    ‖Aᵢ‖_{Y→X} ‖Bᵢ‖_{Z→Y} ‖Cᵢ‖_{X→Z} ≤ 1.

The homotheties at the three vertices cancel in the product. The condition also depends only on the labelled tensor, since rescalings preserving the tensor have scalar product one. To see convexity, choose one apartment per vertex containing the endpoints of a segment. In fixed apartment bases use additive weights α, β, γ with the convention that a vector's additive norm is the minimum of coordinate valuation plus basis weight. Then Hᵢ is the conjunction, over nonzero coordinate products, of the affine inequalities

    v₂(A_ab B_cd C_ef) + α_a − β_b + β_c − γ_d + γ_e − α_f ≥ 0.

Indeed the logarithm to base two of the inverse operator norm of A is the minimum of v₂(A_ab)+α_a−β_b. This follows by evaluating on the source basis vectors. The other two minima have independent coordinate indices. Summing them gives precisely the stated conjunction. Its inequalities persist on the segment, so Hᵢ is geodesically convex.

A common point for all Hᵢ would yield a binary formula. Choose apartments containing the point; subtract one weight at each vertex to fix the three homotheties. All inequalities have rational coefficients since the bases are over Q₂. Their feasible set therefore contains rational weights. A common denominator e yields the totally ramified extension Q₂(π) with π^e=2. In each vertex basis, replace the vector of weight α_a by π^(−eα_a) times that vector, and likewise at Y and Z. These bases make every entry of every marked tensor integral, by the displayed inequalities. To make the arrows themselves integral, for a fixed term let a,b,c be the minimum entry valuations of the three factor matrices. Since a+b+c ≥ 0, use scalars with valuations −a, −b and a+b, respectively, in the extension. Each arrow now has integral entries and their tensor is unchanged. In the three new bases the matrix-multiplication tensor still has its matrix-unit coordinates, and the residue field is exactly F₂. Reduction gives at most 22 simple products, contrary to Tomar's Theorem 1.1. Thus the full intersection is empty. [Tomar, *The rank of 3×3 matrix multiplication over F₂ is 23*, v3](https://arxiv.org/abs/2610.11823v3)

By Ivanov's Theorem 1.1, a finite family of convex sets in this six-dimensional uniquely geodesic space with empty intersection has a subfamily of at most seven with empty intersection. Denote its set of labels by J. If the tensors of J were simultaneously integral over any finite extension, take the three lattice norms of such a model. In lattice bases the product of the three operator norms is at most one for each labelled tensor. Restriction of those vertex norms to the underlying Q₂ spaces gives genuine ultrametric norms. Each restricted arrow has operator norm at most its extension-field operator norm. Thus the restricted norms would give a common point for J in the original Q₂ building. This proves the first assertion, including extensions with larger residue fields. Only the preceding totally ramified specialization uses a binary-rank theorem. [Ivanov, *On Helly's theorem in geodesic spaces*, Theorem 1.1](https://doi.org/10.3934/era.2014.21.109)

## A certificate involving only those labels

Apply the short-word valuation inequalities from [balanced-cycles.md](balanced-cycles.md) to the lists with labels in J. These lists need not span. If their system were feasible, choose a rational solution and make its termwise scalings over K = Q₂(π), π^e=2 as in that argument. All characteristic coefficients of words of length at most nine now lie in the valuation ring. Pad each of the three scaled arrow lists with nine additional maps, the matrix units multiplied by π^q in fixed bases. There are only finitely many short words. Every word using at least one padded map is π^(hq) times a fixed matrix, with h ≥ 1 the number of padded maps. Choose q large enough that all such words are entrywise integral. The original words are unchanged. The padded lists span, and all short words still have integral characteristic coefficients. The spectral-radius and trace-pairing argument gives integral bases for these lists over K. Discarding the padding integralizes J, contradicting the empty intersection. [Breuillard, *On the joint spectral radius*, Theorem 7](https://arxiv.org/abs/2103.09089)

The restricted system is therefore infeasible. Its balanced Farkas witness has support s ≤ 2|J|−1 ≤ 13. Each coefficient is nonzero, belongs to a word with at most nine triples from J, and the resulting product has negative dyadic valuation. The primitive exponents can be taken at most 54^(s−1). In particular there is a universal finite list of possible certificate patterns on seven labels, with total degree in the labelled tensor entries at most 351·54^12.

The implication supplies a small necessary obstruction for an arbitrary 22-product formula. To turn it into a rational rank lower bound of 23, one still has to exclude every such obstruction inside a complete 22-product identity.

## Verification

`MatrixRank.DyadicApartments.rescalable_iff_triples` and `MatrixRank.DyadicApartments.fits_interpolate` kernel-check the scalar rescaling and affine interpolation calculations in an apartment. `BalancedCycles.lean` checks invariance of arbitrary word characteristic polynomials under vertex bases, propagation of the stable submodule, and soundness of each negative-cost certificate. The building, Helly, dyadic descent, spectral theorem, and Farkas extraction are assembled in the written proofs. The full seven-label theorem has not been checked end to end in Lean.

## An exact separating example

Perminov's rational scheme `d2a1f0825fc760b6cce20909a8b293c0997250d4` has 23 products. With the scalar weights absorbed into A, the first nineteen individual cycles have characteristic polynomial t³−t², and the last four have t³−2t²+t. Nevertheless, with **one-based** term labels,

    tr(A₁₈ B₁₈ C₁ A₁ B₁ C₁₈) = 1/2.

This single balanced word on two terms detects a pole invisible to all the individual characteristic coefficients. `BalancedCycleExample.lean` kernel-checks the 729 exact matrix-unit coefficients, both individual polynomial classes, and the mixed trace using only the standard axioms. The example has length 23, so it also exhibits the gap between a denominator obstruction and a contradiction to the entire rational tensor identity. [Perminov dataset, source revision](https://github.com/dronperminov/rank23_3x3_dataset/tree/500c2942cf213d8506a9be76118d3c8d06ba5c05)
