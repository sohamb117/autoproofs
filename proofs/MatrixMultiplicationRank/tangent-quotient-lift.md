# A binary tangent obstruction on 441 equivalent planes

Let the binary matrix multiplication tensor be the sum of twenty simple tensors and a transverse tangent tensor
\[
 W=a'\otimes b\otimes c + a\otimes b'\otimes c + a\otimes b\otimes c'.
\]
On any physical axis whose tangent plane is equivalent to \(L_0=\langle e_{11},e_{12}+e_{21}\rangle\), **at most twelve of the twenty ordinary factors have cosets modulo that plane containing a rank-one matrix**, counted with multiplicity. In particular at most twelve of those factors have matrix rank one. The result applies to the binary reduction forced by a rational length-22 formula whenever deletion of two terms permits an integral model. [Two-pole reduction](deleting-poles.md)

The equivalence on an axis allows invertible left and right changes of basis and transposition. The orbit of \(L_0\) consists of 441 binary planes. Its quotient tensor has rank exactly 20, so projecting away the tangent plane keeps all twenty other products. Among the 127 nonzero cosets of \(L_0\), 39 contain a matrix of rank one. Tomar enumerates every length-20 quotient decomposition in which the sum of the multiplicities on those 39 cosets is at least thirteen. The census gives 540 representative solutions on ten first-factor profiles. Its completeness, including the reduction by symmetries, is an external input. Those symmetries preserve tangent completion, including the transposition that interchanges the second and third factors. [Tomar, §2.2 and proof of Theorem 5.1](https://arxiv.org/html/2610.11823v3#S5)

## An exact test using the two missing slices

Fix any binary plane \(L\) and a quotient decomposition with terms \(\bar a_t\otimes b_t\otimes c_t\). Put \(S=\operatorname{span}\{b_tc_t^\mathsf T\}\). Choose two functionals \(X,Y\) on the first axis whose restrictions to \(L\) form a basis of its dual. The two residual slices lie in \(T(X)+S\) and \(T(Y)+S\). Every pair of matrices in these two cosets can be realized simultaneously. Indeed adding a vector of \(L\) to each \(a_t\) changes the two corresponding scalar coefficients by an arbitrary pair of bits, independently for each term. All contractions by functionals annihilating \(L\) already agree.

For a given projective direction \(Y|_L\), choose \(a\in L\) with \(Y(a)=0, X(a)=1\) and \(a'\in L\) with \(Y(a')=1, X(a')=0\). A tangent completion exists in this direction exactly when there are nonzero \(b,c\) satisfying both conditions
\[
 bc^\mathsf T \in T(Y)+S, \qquad
 T(X)\in S+b\otimes C+B\otimes c .
\]
The first slice gives the rank-one term and the second gives \(b'c^\mathsf T+b(c')^\mathsf T\). The chosen first-factor lifts then give the full tensor equality. Taking \(X+Y\) in place of \(X\) gives the same answer for an admitted center. The second condition can be checked by projecting \(T(X)\) and \(S\) to \((B/\langle b\rangle)\otimes(C/\langle c\rangle)\), whose kernel is exactly \(b\otimes C+B\otimes c\). This test also accepts degenerate tangents if they occur. In a completion by twenty other terms the binary rank 23 of the target forces transversality. [Binary rank theorem](https://arxiv.org/abs/2610.11823v3)

## Exact finite check

Encode physical matrices in row-major order, with bit zero for \(e_{11}\). For \(L_0=\langle1,10\rangle\), the masks 1, 2 and 3 give the three nonzero functionals on the plane by bitwise dot product. For each representative the replay compares every one of the 729 binary coefficients after projecting the first axis and embeds the quotient into its standard coordinate complement. It enumerates all \(511^2\) possible ordered pairs of nonzero factors \((b,c)\) and tests membership in the three affine spaces. For each admitted center it then checks both transverse slices in the double quotient.

| Number of centers in the representative | Representatives | Centers passing the transverse test |
|---:|---:|---:|
| 0 | 96 | 0 |
| 1 | 132 | 0 |
| 2 | 132 | 0 |
| 4 | 84 | 0 |
| 6 | 96 | 0 |

All 1,308 centers occur for the functional with mask 2. Every center fails the transverse test. Cyclic symmetry gives the assertion on each axis separately.

Run `python3 verify.py` in the replay directory. Its only input is the explicit triples. As a separate check of their provenance, run `python3 regenerate.py /path/to/rank333-f2`. This builds the pinned upstream generator with one observation at each completed assignment, reconstructs the ten profile lists, checks the generated certificates against all ten published integers bit for bit, and compares all 540 lists of triples with the replay input. An independent implementation using the annihilator matrices embedded in those certificates gave the same center histogram and zero tangent lifts. [Replay and data](replays/tangent-quotient/) · [Pinned upstream sources](https://github.com/tejasvi/rank333-f2/tree/ecc17abf9983c6b3f94d538a0374131e548f548a/lean/E1G)

Lean 4.19 checks the abstract lifting equivalence (`fits_iff`, `lift_iff`), the transverse change of functional (`change_transverse`), and both annihilator tests (`center_probes_iff`, `dual_obstruction_iff`) with the standard axioms. The finite tangent replay is exact Python arithmetic. The large profile enumeration is Tomar's. Tangent planes of class 479 with at most twelve qualifying cosets, other surviving plane classes, and the rational case without a feasible deletion pair remain open. [Lean source](TangentQuotientLift.lean)
