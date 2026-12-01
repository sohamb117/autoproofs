# Four cancelling products and three integral products

In a rational length-22 zero-diagonal atomic grid, suppose that the three normalized transition parameters are units at two and the nine atomic singleton terms are integral. **At least five of the seven terms outside the atomic families must be nonintegral.** The previous three-term classification gave four. This proof rules out a decomposition of the seven into a block of four with integral sum and three individually integral terms. It allows arbitrary pole orders inside the block. [Three-term classification](three-term-reduction.md)

## Kernel planes of the four-term block

If at least three outside terms are individually integral, select three and let the remaining four form the block. Their sum is integral because the target and every term removed from it are integral. On each axis its rational flattening has rank at most four. All five-rowed minors therefore vanish after reduction modulo two. On each six-dimensional axis there is a binary two-dimensional input plane on which the entire block vanishes.

Write \(T_0\) for the six-by-six-by-six target after subtraction of the baseline atomic terms. Its 54 allowed binary singleton corrections are the six coordinate generators in each of nine singleton subspaces. Call their span \(S\). The earlier physical-coordinate calculation gives \(T_0\) and its cyclic invariance directly from the 729 multiplication coefficients. On any selected plane, the restriction of \(T_0\) modulo the restricted \(S\) is consequently the sum of at most three ordinary simple tensors. An integral simple tensor reduces to a simple tensor or zero. For all 63 nonzero single-input directions, the replay checks that the target slice lies outside the span of the restricted singleton corrections. Thus any completed residual has mode rank six, and the three ordinary factors must span at least two dimensions on every axis. [Coordinate derivation](hollow-reduction.md) · [Physical replay](replays/atomic-grid/hollow_coordinates.py)

## Matching the three ordinary products

Consider a plane with ordered basis \(u,v\). A first factor restricts to one of three nonzero binary labels, or to zero. The three restrictions span the dual plane since no nonzero input has zero residual slice. Up to reordering, the possibilities are one zero with two distinct nonzero labels, one repeated label with a distinct third label, and three distinct nonzero labels. An ordinary term active on a direction contributes one of \(63^2=3969\) nonzero six-by-six outer products on the other axes.

For each direction, reduce the target and all 3,969 outer products modulo the restricted singleton corrections. A one-term match is a direct lookup. A two-term match pairs an outer product with every product whose quotient value is its difference from the target. In the three-distinct-label case, each of the directions \(u,v,u+v\) requires a particular pair of the three products. In the repeated-label case one direction requires the repeated pair and another requires the single product. With one vanishing term, two single-product lookups determine the other two. Finally check the full two-slice target modulo the restrictions of the 54 generators on the *same* plane. This last step enforces simultaneous solvability across its two slices.

| Restrictions of the three ordinary factors | Plane records across the 651 planes |
| --- | ---: |
| One zero, two distinct nonzero | 1,392 |
| One repeated, one distinct | 1,278,168 |
| Three distinct nonzero | 153,356 |

In the first case allow every outer product for the missing slot, including a completely zero term. A directed edge records the three factors on its two axes with their simultaneous product labels. To match three axes, first form cycles after forgetting the within-axis order. Then try all orders and require each of the three paired lists to be an edge. Check the first-factor restrictions against the recorded plane choices in all three orientations. Permutations of slots with identical products are included.

| Stage | Count |
| --- | ---: |
| Pairs of axis lists with simultaneous term order, modulo term permutations | 6,141,668 |
| Directed pairs after forgetting the within-axis order | 5,395,786 |
| Directed cycles with a specified first axis | 24,807,285 |
| Cycles with compatible term orders | 12,643,359 |
| Labelled triples with a matching plane on every axis | 322,500 |

## Checking a common choice of singleton coefficients

For every surviving labelled triple and every choice of its three matching planes, impose all three boundary restrictions on a single list of 54 unknown bits. Solve the combined linear system by binary elimination and enumerate its entire affine solution space. For each one, retain four standard input vectors on every axis that extend its plane to a basis. These give a \(4\times4\times4\) binary core. For a genuine rational scheme, taking the same four standard inputs before reduction restricts the integral value of the rational four-term block. Hence the resulting binary core must itself be the reduction of a rational tensor of rank at most four.

There are 139,266 compatible choices of labelled factors and planes, 165,186 choices including the singleton coefficients, and **62,147 distinct packed cores**. For every one, the 24-by-16 first Koszul matrix has an invertible 13-by-13 minor. The Python replay selects the original rows and columns, constructs the inverse of the square minor, and multiplies to verify the identity. Only the first axis and the full four-dimensional slice space are needed. [Search](replays/atomic-grid/hollow_four.cpp) · [Independent minor checks](replays/atomic-grid/hollow_four_koszul.py)

For a simple tensor, its first Koszul matrix factors through exterior multiplication by its first factor. That map kills the factor itself, so it has rank at most three in dimension four. Rank subadditivity gives at most twelve for the sum of four simple tensors. Lean 4.19 proves this matrix-rank bound over any field. All 13-rowed minors of a rational tensor of rank at most four therefore vanish; if the tensor entries are integral at two, the minors also vanish after reduction. This contradicts the certified minor of every candidate. The finite search and the specialization argument are outside the Lean theorem. [Lean rank bound](HollowFour.lean)

Run the replays from the repository root with Python and a C++20 compiler supporting `__uint128_t`.

```sh
python3 proofs/MatrixMultiplicationRank/replays/atomic-grid/hollow_coordinates.py
c++ -std=c++20 -O3 proofs/MatrixMultiplicationRank/replays/atomic-grid/hollow_four.cpp -o /tmp/hollow-four
/tmp/hollow-four /tmp/hollow-four-cores.txt
python3 proofs/MatrixMultiplicationRank/replays/atomic-grid/hollow_four_koszul.py /tmp/hollow-four-cores.txt
```

Using the same four rational annihilators to track one distinguished pole raises the lower bound to six nonintegral outside terms. [Five-term reduction](five-term-reduction.md)
