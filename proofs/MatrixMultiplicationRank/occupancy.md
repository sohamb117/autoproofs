# How many coefficient images fit in a line or plane?

In a rational or complex 3×3 matrix multiplication formula with at most 22 nonzero terms, fix any one of its three coefficient lists. At most **six** images lie in a line, **eleven** in a plane and **ten** in the union of any two distinct lines. If a plane contains eleven, at most four of them lie in any single line. The same bounds hold for row spaces by transposition and cycling the formula. At length at most 21 the line and plane bounds improve to four and nine.

## An elimination valid on every subspace

For an endpoint subspace U⊂X choose a complement V. Write G={t : im Aₜ⊂U}, g=|G|, and let E span {Cₜ|ᵤ : t∉G}, with e=dim E. Let Rᵥ denote the rank of the rectangular multiplication on the complementary block. Two bounds are available:

1. Project the first factors onto V, deleting G. The tensor on V with last factors restricted to U is zero, and that with last factors restricted to V is the full rectangular target. Select e of the remaining Cₜ|ᵤ that form a basis of E. Extend the assignment Cₜ|ᵤ↦Cₜ|ᵥ on that basis to a linear map L. Replace every remaining last factor by Cₜ|ᵥ−L(Cₜ|ᵤ). The selected terms vanish, and the zero block makes the output unchanged. Hence **g+e+Rᵥ≤r**. The choice of basis indices is arbitrary.
2. On the U diagonal, quotient the last factor by E. Only G can contribute, so **g is at least the rank of this quotient**. By trace duality it is rectangular multiplication restricted to the annihilator of E on that axis. [Restricted rectangular rank bounds](hyperplane-cuts.md)

These are the external and internal restrictions underlying occupancy bounds. For comparison, Ivanov's length-20 argument uses point and plane capacities and the same substitution principle. The rank-14 hyperplane and the classification of rank-11 pencil quotients sharpen the length-22 equality cases here. [Ivanov, proof notes](https://github.com/AIV5/mmrank21/blob/bcb9b1d3cfb03a7286d5494b4a1fdafe027d2777/docs/proof-notes/rank21-en.tex)

## Lines

When U is a line, Rᵥ=15. The U quotient by an e-dimensional last-factor space is a singleton rectangle of rank 3(3−e). Thus g+e+15≤r and 9≤g+3e. At r≤22 they give g≤6. Equality forces r=22 and e=1. Likewise g=5 forces r=22 and e=2. In either case eliminating any e basis indices gives an optimal fifteen-product complementary rectangle.

If g=6, any two of the sixteen projected first factors outside G have distinct projective directions. Indeed the crossing theorem supplies at least five outside indices with nonzero last restriction to U. Since e=1, any one of these can be eliminated, and one may choose it to retain the pair under scrutiny. Two proportional directions would contradict the hyperplane lower bound of 14 for the fifteen-term rectangle. At g=5 the same argument shows that, if two outside projected first factors are proportional, the last restrictions of all the other outside indices span at most a line.

## Planes

For dim U=2, the complementary rectangle has rank nine. The three possible U quotient lower bounds for e=0,1,2 are respectively 15,14,11. The last value follows because a four-dimensional subspace of 3×2 matrices either has full image support and rank at least 12 (three right-hand columns), or consists of all maps into a fixed plane and has rank 11. Now g+e+9≤r gives g≤11. At g=11 necessarily r=22 and e=2. At r≤21, a putative g=10 would force e≤2 and thus require at least eleven terms.

In the eleven-term equality case the U quotient must be the rank-11 rectangle. Its dimensions are ⟨2,3,2⟩, reducing the third index space from three to two. Only the last coefficient space was quotiented; projecting the compatible block leaves the first factors Aₜ:Y→U of all eleven terms unchanged. More explicitly, for Cₜ:U→Z its dual test is a map Z→U. After transposing to the 3×2 convention, the low-rank case requires those tests to vanish on a fixed line in Z. The quotient is multiplication on Z modulo that line and uses the corresponding projections of B and C. These operations leave A unchanged, as claimed.

Split U into any line and a complement inside this optimal rectangle. Both diagonal singleton blocks have rank six. If h of its first-factor images lie in the chosen line and f is the outside last-factor dimension, elimination gives h+f+6≤11. If f=0 the other six-dimensional block has to be computed by those h alone, so h≥6, contradicting the bound. Hence f≥1 and h≤4.

Two distinct lines span a plane. Their nonzero coefficient images are disjoint, so their combined occupancy is at most ten if the plane contains at most ten. If it contains eleven, the preceding argument bounds their combined occupancy by eight. It follows also that the union of three lines contains at most fifteen images.

Lean 4.19 verifies elimination after a spanning family has been identified, and checks the four numerical capacity implications. The identifications of rectangular quotients and equality cases are the linear-algebra arguments above. The conditions apply to arbitrary coefficient ranks and give no upper bound on how many distinct lines a candidate may use. [Lean statements](Occupancy.lean)
