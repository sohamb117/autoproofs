# The ordinary pair span avoids the whole tangent block

Suppose binary matrix multiplication admits twenty ordinary products and a transverse tangent
\[
 W=a'\otimes b\otimes c+a\otimes b'\otimes c+a\otimes b\otimes c'.
\]
Let \(S_{BC}=\operatorname{span}\{b_i\otimes c_i:1\le i\le20\}\), and put \(L_B=\langle b,b'\rangle\), \(L_C=\langle c,c'\rangle\). Then
\[
 \dim S_{BC}=20,\qquad S_{BC}\cap (L_B\otimes L_C)=0 .
\]
The same holds for both other pairs of axes. In particular, reduction modulo the four-dimensional local block preserves the linear independence of the twenty ordinary pair matrices. Each ordinary term has at most one of its three factors in the respective tangent planes. This applies to the tangent residue forced by a rational formula of length at most 22 with a feasible two-term deletion. [Two-pole reduction](deleting-poles.md)

The argument uses minimality. In a minimal decomposition the matrices obtained by pairing the last two factors are linearly independent. If one belonged to the span of the others, its first factor could be distributed among them to remove a product. Equivalently, the other pair matrices would still span all first-axis slices. Binary matrix multiplication has rank 23, so adding any three-product expression for this same \(W\) to the ordinary products gives a minimal decomposition. [Tomar, Theorem 1.1](https://arxiv.org/abs/2610.11823v3)

Write \(E_{ij}=b_i'\otimes c_j'\) in local bases \((b_0',b_1')=(b,b')\), \((c_0',c_1')=(c,c')\). The two slices of \(W\) are \(P=E_{00}\) and \(N=E_{01}+E_{10}\). The following triples of simple matrices each span both slices, so each gives a three-product expression for \(W\).

| First matrix | Second matrix | Third matrix |
|---|---|---|
| \(E_{00}\) | \(E_{01}\) | \(E_{10}\) |
| \(E_{00}\) | \(E_{11}\) | \((b+b')\otimes(c+c')\) |
| \(E_{00}\) | \((b+b')\otimes c'\) | \(b'\otimes(c+c')\) |

These give all three distinct hyperplanes through \(\langle P,N\rangle\) in the binary four-space. Modulo \(\langle P,N\rangle\) they are the three lines of a two-dimensional binary space, so their union is the whole block. Minimality gives zero intersection of \(S_{BC}\) with each hyperplane, proving the stated intersection, including for linear combinations of ordinary matrices.

There is a second application to the length-21 cubic case. Write the binary target as eighteen ordinary products plus \(\sum_{i+j+k=2}a_i\otimes b_j\otimes c_k\) with all three local factor lists independent. Project modulo \(a_0\). The surviving part of the cubic is a transverse tangent with the same two slices \(P,N\) in \(\langle b_0,b_1\rangle\otimes\langle c_0,c_1\rangle\). The projected formula uses \(18+3=21\) products, and its binary point quotient has rank at least 21. Applying the same minimality proof shows that the eighteen ordinary \(BC\) matrices are independent modulo that four-space. Repeating on the other axes gives all three statements simultaneously. [Cubic reduction](unequal-three-poles.md) · [Tomar, proof of Corollary 3.2](https://arxiv.org/html/2610.11823v3#S3.SS2)

Lean 4.19 proves that every local binary matrix occurs in a triple span, that each triple spans both slices, that a minimal slice cover is independent and that independence for the three expansions gives disjointness from the entire block. All four theorems use the standard axioms. The binary rank and quotient lower bounds are external. [Lean proof](TangentSpanDisjoint.lean)
