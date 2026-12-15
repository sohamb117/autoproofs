# Binary exclusion for an integral zero-diagonal atomic grid

Suppose a rational formula of length at most 22 has three cyclic atomic test bases and six nonzero entries in each transition. In the normalized coordinates of [the six-entry classification](six-entry-grids.md), **at least one individual rank-one summand has an entry with even denominator**. The triangular orbit was handled by the earlier binary cover. The argument below handles the zero-diagonal orbit, including the loss of independence of the reduced test covectors. It gives a necessary condition on rational schemes. The rank-22 question over the rationals remains open.

## Coordinates of the seven remaining terms

Assume every individual tensor summand is integral at two. The three normalized transition parameters are units by the common-triangle argument in the classification. Write \(e_j\) for the three coordinate columns, \(H_j\) for the row with ones off position \(j\), and \(w=(1,1,1)^T\). All three transition matrices reduce to the matrix with rows \(H_j\). The six common triangles reduce to

\[
(e_j H_l)\otimes(e_k H_j)\otimes(e_l H_k)
\qquad (j,k,l\text{ distinct}).
\]

For the singleton at the third-axis test \(e_jH_j\), the first two coefficient matrices reduce to \(e_j e^j\) and \(wH_j\), with the weight absorbed on the third axis. Indeed, the other two intermediate columns are the coordinate vectors away from \(j\), forcing the dual row at \(j\) to be proportional to \(e^j\). Scale the singleton intermediate column to have entry one in position \(j\). Its adjugate representative has unit entry there and reduces to \(w\). The first two factors have unit entries, so integrality of the tensor makes its normalized third factor integral too. Its values on the three atomic tests are \(\delta_{jk}\). Apply cyclic rotation to obtain the other six singletons.

For each \(p\) take six further inputs in each physical matrix space, with indices read modulo three,

\[
a_p=e_p(e^p+e^{p+1}),\qquad b_p=e_p e^{p+1}.
\]

Together with the three atoms these form a basis. A baseline third coefficient for the singleton is \(e_{j+2}e^j\). It has the required three atomic evaluations and vanishes at all six additional inputs. The difference from the actual third coefficient can take arbitrary values on those six inputs. On the six inputs in the order \((a_0,a_1,a_2,b_0,b_1,b_2)\), the singleton's first coefficient is the vector \(E_j\) supported at \(a_j\). Its second is \(L_j\), supported at the two \(b_i\) for \(i\ne j\).

Subtract the six triangles and nine baseline singletons from multiplication. The 513 entries with any atomic input vanish. Write \(T_0\) for the other 216 entries. The at most seven remaining summands must sum on those entries to

\[
T_0+\sum_j\bigl(f_j\otimes E_j\otimes L_j+
 L_j\otimes g_j\otimes E_j+E_j\otimes L_j\otimes h_j\bigr)
\]

for some six-component vectors \(f_j,g_j,h_j\). Each integral simple tensor reduces to a simple tensor or zero by redistributing valuations between its factors. Pad to seven terms with zeros. On axis \(A\), let \(P^A_i,Q^A_i\in\mathbb F_2^7\) record the evaluations at \(a_i,b_i\) across the seven terms. Use the same convention on axes \(B,C\), and write \(x_A=Q^A_0+Q^A_1+Q^A_2\). For seven-bit rows set \([u,v,w]=\sum_t u_t v_t w_t\).

## Restrictions checked by the finite search

The following conditions and their cyclic rotations hold for every assignment of the nine unknown singleton factors.

* The pure blocks give \([P^A_i,P^B_j,P^C_k]=1\) and \([Q^A_i,Q^B_j,Q^C_k]=0\) for all indices.
* For every \(k\), both \(b_k\) and \(b_0+b_1+b_2\) annihilate \(L_k\), eliminating the unknown singleton coefficient in the mixed block with third input \(a_k\). The resulting equations are

\[
\begin{aligned}
[Q^A_k,Q^B_j,P^C_k]&=0, & [x_A,Q^B_j,P^C_k]&=\delta_{jk},\\
[Q^A_k,P^B_j,P^C_k]&=0, & [x_A,P^B_j,P^C_k]&=1.
\end{aligned}
\]

* On the full slice at \(b_0+b_1+b_2\), the arbitrary singleton choices affect just three bits. The eight possible slice matrices have ranks \(6,5,5,5,5,5,5,6\). Each active term supplies a matrix of rank at most one, so \(x_A\) has Hamming weight at least five.

The Kronecker-delta equations imply that the three \(Q^B_j\) are independent and that coordinatewise multiplication by \(x_A\) is injective on their span. The same conclusions hold cyclically. The coordinate identities and five independent rows for each distinguished slice are checked with Lean 4.19. A separate Python replay constructs all 729 entries with binary physical matrices. [Lean identities](HollowReduction.lean) · [Coordinate replay](replays/atomic-grid/hollow_coordinates.py)

## Exhaustion in seven term coordinates

1. Enumerate every three-dimensional subspace of \(\mathbb F_2^7\) by spanning independent triples. Use simultaneous permutations of the seven terms to select one representative for the first axis. Its space must contain a vector of weight at least five.
2. For each representative \(U\) and candidate second space \(V\), enumerate the third spaces \(W\) inside the orthogonal complement of all coordinatewise products \(uv\). This implements the pure \(Q\) block. Keep triples allowing a weight-at-least-five vector in each space to give the three cyclic injections above.
3. For ordered bases of these spaces with sums of weight at least five, impose the first line of mixed equations. For each pair of consecutive bases \(Q^A,Q^B\), the test enumerates the seven-bit rows that could serve as each \(P^C_k\). Keep cycles with a nonempty choice for all nine rows.
4. Search those nine finite row domains. The second line of mixed equations tests each assigned pair on consecutive axes. The pure \(P\) equations test each assigned triple. Branch on every value in the smallest remaining domain until a contradiction or a complete assignment.

| Stage | Count |
| --- | ---: |
| Three-dimensional binary subspaces | 11,811 |
| Eligible first-space representatives | 33 |
| Triples of spaces after the cyclic injection tests | 1,015 |
| Ordered triples of bases after the first mixed equations | 13,728 |
| Row-assignment search nodes | 270,470 |
| Complete assignments | 0 |

The exhaustive step uses standalone C++20 and integer bit operations. The orbit enumeration and search are outside the Lean theorem. Run the two replays from the repository root. [Exhaustive search](replays/atomic-grid/hollow_codes.cpp)

```sh
python3 proofs/MatrixMultiplicationRank/replays/atomic-grid/hollow_coordinates.py
c++ -std=c++20 -O2 proofs/MatrixMultiplicationRank/replays/atomic-grid/hollow_codes.cpp -o /tmp/hollow-codes
/tmp/hollow-codes
```

## Where a pole can occur when the transitions are units

Keep the zero-diagonal pattern and assume that all three normalized transition parameters are 2-adic units. Allow arbitrary denominators on the individual summands. **At least one of the seven terms outside the atomic families must attain the largest pole order.** If exactly one of those seven does so, its leading binary tensor must match one of 594 possibilities below.

To see this, keep the normalized coordinate vectors and lift the six inputs from the binary construction to integral inputs over the rationals. Together with the rational atomic inputs these give an integral basis at two, since their reductions are a basis. Each common triangle is integral under the unit hypothesis. For each singleton its first two prescribed factors are integral with nonzero reduction, cyclically. Choose its baseline third coefficient by prescribing the three atomic evaluations and zero on the other six inputs. This is integral by the basis property. Its free correction belongs to the annihilator of its three atomic inputs. The same annihilator on each axis contains the corresponding factor of every term outside the atomic families.

Let \(d>0\) be the maximum pole order of the individual summands, measured by the most negative valuation among their tensor entries. Such a pole exists by the finite exclusion above. Multiply the formula by \(2^d\) and reduce. The target, common triangles and baseline singletons vanish. Each term of maximal pole order has a nonzero leading residue. For a singleton the residue belongs to one of the nine subspaces

\[
\mathbb F_2^6\otimes E_j\otimes L_j,\qquad
 L_j\otimes\mathbb F_2^6\otimes E_j,\qquad
 E_j\otimes L_j\otimes\mathbb F_2^6.
\]

Their supports are disjoint across the three families, since two different families prescribe opposite blocks on one axis. Within a family, distinct \(j\) have different coordinates at the \(E_j\) position. These subspaces therefore give a direct sum \(S\) of dimension 54. Singleton residues cannot cancel by themselves. At least one outside term attains order \(d\), and its residue remains simple and nonzero on the six coordinates because its primitive factors annihilate the atomic tests.

Suppose exactly one outside term attains order \(d\). Its residue belongs to \(S\). Here is the full list of simple tensors in \(S\), up to cyclic rotation:

| Form | Number including rotations | Leading singleton residues needed |
| --- | ---: | ---: |
| \(q\otimes E_j\otimes L_j\), with \(q\ne0\) | 567 | 1 |
| \(E_k\otimes(E_j+L_k)\otimes L_j\) | 27 | 2 |

Indeed every generator vanishes on the all-\(a\) and all-\(b\) coordinate blocks. A nonzero simple tensor in \(S\) must therefore have one factor supported in the \(a\) block and another supported in the \(b\) block. For any cyclically consecutive factor pair, if the first has nonzero \(a\) part and the second has nonzero \(b\) part, those two parts must equal \(E_j,L_j\) for a common \(j\). In that block the coefficient matrix for the pair is a sum of \(E_j\otimes L_j\) after fixing the third coordinate. A rank-one matrix in this span uses a single \(j\), since the \(E_j\) are coordinate vectors and the three \(L_j\) are distinct over the binary field. If consecutive pure \(a\)- and pure \(b\)-factors occur in this order, this is the first row of the table. Otherwise the three factors are a pure \(a\)-factor, a mixed factor, and a pure \(b\)-factor in cyclic order. Applying the pair constraint to both adjacent pairs gives the second row. Conversely its two displayed summands belong to distinct singleton subspaces. The direct sum makes this representation unique.

A separate Python replay builds the 54 generators and checks their span against all \(63^3=250{,}047\) nonzero simple tensors. This condition still allows the listed leading residues, multiple outside terms of largest order, and transitions with nonunit parameters. [Pole replay](replays/atomic-grid/hollow_poles.py)

## Cancellation in pairs of rational summands

Assume that the three normalized hollow parameters are units at two and that the nine singleton terms are individually integral. **The seven outside terms cannot be partitioned into integral sums of one or two terms each.** In particular, at least three outside terms must be nonintegral. Six nonintegral terms arranged into three separately cancelling pairs are excluded as well.

Consider two nonintegral simple tensors whose sum is integral. Their pole orders are equal, say \(d\ge1\). Set \(t=2^d\). After multiplication by \(t\) their primitive leading tensors agree modulo two, so they have a common unit pivot. Normalize each of the three factors of each primitive tensor to equal one in the pivot position. Keep the scalar weights \(u,v\) outside the factors. The integral sum, evaluated first at the pivot and then by varying one coordinate at a time, gives \(u+v=0\pmod t\) and equality of the corresponding factor coordinates modulo \(t\). Both weights are units. Write \(u+v=ts\) and the factors of the second tensor as \(a+t\dot a,b+t\dot b,c+t\dot c\) in terms of the first. Expanding their sum and dividing by \(t\) gives the following tensor modulo two:

\[
(s a+v\dot a)\otimes b\otimes c
 +a\otimes(v\dot b)\otimes c+a\otimes b\otimes(v\dot c).
\]

The division uses integral coordinates and applies at every finite pole order. This first-order expression is represented by the coefficient of \(\epsilon\) in the product of three elements of the dual-number algebra \(D=\mathbb F_2[\epsilon]/(\epsilon^2)\). Lean checks the unit cancellation and the polynomial expansion including its higher-order remainder. [Pair identities](HollowCollisions.lean)

For a partition with \(p\) cancelling pairs, the binary coordinate equations consequently hold in the seven-dimensional algebra \(\mathbb F_2^{7-2p}\times D^p\). The trilinear form sums the ordinary coordinate products and the coefficient of \(\epsilon\) from each dual-number product. For three local coordinates \(x,y,z\) the latter is \(x_1y_0z_0+x_0y_1z_0+x_0y_0z_1\). The lower bound five on the distinguished slice now bounds the rank of contraction by \(x_A\) in this algebra: the physical slice is that contraction restricted by two linear maps. An ordinary coordinate contributes its binary value; a dual coordinate contributes two if \(x_0=1\), and \(x_1\) otherwise. The orthogonality, injection and mixed-block equations use this same trilinear form throughout. For orbit reduction only ordinary coordinates and whole dual blocks of the same kind are permuted.

| Cancelling pairs | Ordinary terms | First-space representatives | Subspace triples | Ordered basis triples | Search nodes | Completions |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 7 | 33 | 1,015 | 13,728 | 270,470 | 0 |
| 1 | 5 | 326 | 9,004 | 133,488 | 1,690,244 | 0 |
| 2 | 3 | 1,486 | 38,962 | 606,192 | 5,823,024 | 0 |
| 3 | 1 | 2,162 | 64,082 | 1,188,672 | 9,922,880 | 0 |

The C++ replay accepts the number of pairs as its single argument (default zero). It checks the contraction ranks for every algebra element and cyclic symmetry on all \(128^3\) triples before enumerating. The conversion from rational paired summands to binary terms is proved above; the enumeration is external to Lean. The subsequent three-term classification strengthens this to integral blocks of size at most three. [Triple reduction](three-term-reduction.md) [Exhaustive search](replays/atomic-grid/hollow_codes.cpp)
