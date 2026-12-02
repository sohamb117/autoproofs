# Three rational summands with the same pole order at two

Suppose a rational formula for matrix multiplication has exactly three summands of negative 2-adic valuation, all of valuation −k. Write d = 2^k. Multiplying their sum by d gives three primitive simple tensors whose binary reductions are nonzero and sum to zero. The binary circuit theorem proves that two factor directions agree in all three tensors, while in the remaining direction the three factors are p, q and p+q, with p and q independent. The theorem also supplies a 2×2 coordinate minor that is odd. [Binary circuit proof](DyadicLeading.lean)

Cyclically permute the modes so that the first direction varies. Choose a unit pivot in each common direction, normalize both pivots to one in each summand and absorb the scalars in the first directions. The sum of the three first factors is divisible by d. The odd minor of the first two gives a left inverse over the rationals with odd denominator, which forces the differences in each common direction to be divisible by d as well. The exact divided tensor is

$$
A\otimes y\otimes z
+ p\otimes b_1\otimes z + q\otimes b_2\otimes z
+ p\otimes y\otimes c_1 + q\otimes y\otimes c_2
+ d(p\otimes b_1\otimes c_1 + q\otimes b_2\otimes c_2).
$$

Modulo two this is a restriction of multiplication in the three-dimensional square-zero extension of the binary field by a two-dimensional vector space. For comparison, two equally singular summands give the tangent tensor associated with the two-dimensional dual numbers. A putative rational rank-22 formula with exactly three summands of this equal pole order has at most nineteen other products after reduction, so its square-zero residue must have binary tensor rank at least four by Tomar's rank-23 lower bound. [Normalization and square-zero algebra proof](DyadicTriple.lean) · [Binary lower bound](https://arxiv.org/abs/2610.11823)

Projecting at each common factor proves that a formula of length at most 22 in this class must have length exactly 22. Both shared axes of the residue have dimension three, and three additional three-space classes are excluded. [Two point quotients](three-pole-quotients.md) · [Unequal orders and the cubic case](unequal-three-poles.md)

The dataset has 2,154 schemes with exactly three nonintegral summands at two. In 2,095 schemes all three valuations are −1. Of the remaining 59, 58 have valuation multiset (−2,−2,−1) and one has (−3,−3,−2). The equal-order computation applies to the 2,095 formulas.

| Binary rank of their square-zero residue | Formulas |
| ---: | ---: |
| 3 | 35 |
| 4 | 1,995 |
| 5 | 65 |

For every one of the 2,095 formulas, an independent reconstruction of the regular summands and the five displayed residue terms matched all 729 tensor entries over the binary field. The rank computation enumerates superspaces of the residue's slice space obtained by adjoining rank-one matrices. A space of dimension r admits an r-product cover precisely when its rank-one matrices span it. The search stops at the first such dimension. A second exact binary search allows the full 41-dimensional linear space displayed by the first five terms with p, q, y and z fixed. It also allows each retained ordinary product to change any single factor. All 41,900 choices of a deleted ordinary product failed. This rules out that construction on the tested seeds. The existence of an unrestricted rational rank-22 formula remains open.

These counts come from native computations in the reproduction archive. Lean 4.19 kernel-checks the binary circuit and the algebraic normalization. [Reproduction package](replays/three-pole-residues.tar.gz)

The archive SHA-256 is `1b96f3f6717ea66d3805b290ade445e93a72bc40ab52be98374d06d817e00a1c`.
