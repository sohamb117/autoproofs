# Three-axis obstruction from atomic rank-one tests

Call a nonzero physical matrix an *atomic test* when exactly three terms detect it. Such a test has rank one: the multiplication slice at a rank-s input has matrix rank 3s. A full symmetric witness of minimum support nine supplies three atomic tests xⱼσⱼ with independent xⱼ and independent σⱼ. [Nine-term witness theorem](symmetric-witness.md)

Suppose two axes each admit three such atomic tests. If all nine pairings between their bases at the common index space are nonzero, then **two distinct atomic tests up to scale on the third axis imply a formula length of at least 23**. This result allows arbitrary ranks and coefficients on the other terms. Consequently a length-22 formula cannot have three full nine-term symmetric witnesses if any one of the three transition matrices is entrywise nonzero.

## Pairwise intersections are exact

Use physical inputs A:X→Y, B:Y→Z and C:Z→X, and coefficient matrices of the opposite orientations as in the trace formula. For the tests on the C and A axes write

    Cʲ=xⱼσⱼ,      Aᵏ=yₖξₖ,      Xₖⱼ=ξₖ(xⱼ).

Each displayed vector or covector family is a basis of its three-space. In the triple supporting Cʲ the first coefficients are xⱼ times a basis of Y*, and the middle coefficients are a basis of Y times σⱼ. These two middle-index bases are dual after scalar normalization. Indeed the slice evaluates the perfect pairing on the three coordinates of A xⱼ and σⱼ B, and the three rank-one terms constitute a minimal three-term decomposition of that pairing. The same argument applies to Aᵏ, where the middle coefficients have image line ⟨yₖ⟩. In particular the supports of different tests within either displayed family are disjoint.

A common term for Cʲ and Aᵏ must have middle coefficient proportional to yₖσⱼ. It is unique if it exists, since the three middle coefficients on Cʲ are independent. Testing the identity on the pair and leaving B free gives precisely the middle matrix Xₖⱼ yₖσⱼ. Therefore **the two supports intersect in one term exactly when Xₖⱼ≠0**, and are disjoint otherwise. This fact applies for every invertible X, including sparse ones.

## The residual when all nine pairings are nonzero

If every Xₖⱼ≠0, the two nine-term supports coincide. Their common indices form a three-by-three grid. Let yᵏ denote the basis dual to yₖ and zʲ the basis dual to σⱼ. On a physical input (A,C) write aₖ=yᵏA and cⱼ=Czʲ. The (k,j) coordinate of the output AC is aₖ(cⱼ). Within triple j the grid's three middle vectors are the three yₖ, so the corresponding first coefficient in cell (k,j) is proportional to xⱼ yᵏ. Within triple k its three middle covectors are the σⱼ, so the third coefficient is proportional to zʲξₖ. The scalar of the grid term is fixed by evaluating at Aᵏ,Cʲ. Its net contribution in this output coordinate is

    aₖ(xⱼ) ξₖ(cⱼ) / Xₖⱼ.

Thus the residual after removing nine terms has (k,j) entry aₖ(Pₖⱼcⱼ), where Pₖⱼc=c−xⱼξₖ(c)/Xₖⱼ. This map has kernel ⟨xⱼ⟩ and equals the identity on ker ξₖ. Each cell therefore gives a perfect pairing between the two-dimensional spaces of aₖ modulo ξₖ and cⱼ modulo xⱼ. Different row and column groups can be chosen independently. [Projection identities](AtomicGrid.lean)

Consider any atomic test on the B axis, writing it as zν. It detects all grid cells with σⱼ(z)ν(yₖ)≠0. These cells form a nonempty Cartesian product of row and column indices. Every term detected by zν has first coefficient with row line ⟨ν⟩ and third coefficient with image line ⟨z⟩, by the same perfect-pairing argument. On a grid cell these are ⟨yᵏ⟩ and ⟨zʲ⟩, respectively. Hence zν is the single coordinate test zʲyᵏ up to scale. Exactly one of its three terms lies in the grid. The other two have their inputs confined to row k and column j: their evaluations on (A,C) use only aₖ and cⱼ. Distinct such tests select distinct cells, and their two further terms are disjoint because a nonzero first or third coefficient would otherwise have two different lines.

## Counting terms in an untouched row

Choose h distinct atomic tests on the B axis and delete the grid and their 2h further terms. For any unselected cell (k,j), by supporting the inputs on row k and column j one still obtains the full corresponding output line using its perfect pairing. The residual has zero coordinates on every selected cell since all terms detecting the corresponding test were deleted.

Let d be the number of unselected cells in a row with d≥1. The 9−h−d unselected coordinates outside this row are independent output projections of the residual. Eliminate that many output terms by subtracting a linear function of those projections from the coordinates on the row. Now restrict inputs to the fixed row and its d unselected column groups. Every outside projection vanishes on this restriction. The remaining d outputs consist of d perfect pairings with the same two-dimensional row input and d independent two-dimensional column inputs. Flattening the column inputs gives rank 2d. Indeed, in each column choose coordinates dual to the fixed row coordinates through its own perfect pairing; the resulting 2d-by-2d matrix is the identity. Thus the original formula has length at least

    9 + 2h + (9−h−d) + 2d = 18 + h + d.

The same bound holds using a column. For h=2 there is a row containing neither selected cell, so d=3 and the bound is 23. In particular a dense pair of nine-term witnesses in a hypothetical length-22 formula permits at most one projective atomic test on its third axis. This argument uses ordinary rank and no external rectangular rank bound. [Lean proof of the row bound](AtomicGrid.lean)

## Sparse transition matrices on three axes

For three atomic test bases Cʲ=xⱼσⱼ, Aᵏ=yₖξₖ and Bˡ=zₗνₗ, set Yₗₖ=νₗ(yₖ) and Zⱼₗ=σⱼ(zₗ). A triple intersection occurs precisely when XₖⱼYₗₖZⱼₗ≠0. To see this, test the trace identity on those three inputs. Its left side is the displayed product and its right side has at most one contributing term by the pairwise result. A contributing term has nonzero evaluation in every factor.

For each l, let Qₗ be the support of row l in Y and Pₗ the support of column l in Z. The nonzero cells of X on Qₗ×Pₗ form a matching: two such cells sharing k or j would give two common terms for the same pair Aᵏ,Bˡ or Cʲ,Bˡ. This gives further constraints independent of the formula length.

* If X has eight nonzero cells, Y and Z each have at most four. The unique missing cell allows only 1×1, 1×2 or 2×1 rectangles. Every larger allowed rectangle contains that missing cell. There cannot be two 2×1 rectangles, since their two singleton Pₗ would give dependent columns of Z; the same reasoning with the rows of Y excludes two 1×2 rectangles.
* If all three matrices have at least six nonzero entries, all three have exactly six. To see this, suppose X has at least seven. A matching on Qₗ×Pₗ then requires |Qₗ|+|Pₗ|≤4. Summing and using the assumed lower bounds gives equality for every l. Each of the three possible rectangle shapes with that sum requires two missing cells, so X has exactly two missing cells and both belong to every rectangle. Those two cells have either two distinct row indices or two distinct column indices. In the first case these row indices belong to every Qₗ, exhausting all six entries of Y and leaving Y with a zero column. In the second case Z has a zero row. Both contradict invertibility.

Lean 4.19 checks the projection kernel, image and fixed-point identities and the row-substitution inequality for arbitrary finite row and output sizes. The conversion of physical test supports into the grid and the sparse-support deductions are proved here. When all three transitions have exactly six nonzero entries, two support patterns survive; the triangular one admits a six-parameter reduction and an obstruction over F₂. [Six-entry grids](six-entry-grids.md) The unrestricted case remains open.
