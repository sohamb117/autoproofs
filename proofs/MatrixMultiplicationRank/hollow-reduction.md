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
