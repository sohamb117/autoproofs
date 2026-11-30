# Matrix-valued probes exclude all seven remaining fixed lists

For every one of the first 100 zero-based Perminov formulas, choose any axis, delete any one of its 23 products and retain the 22 factors on the chosen axis. **None of the 6,900 resulting lists admits a rational matrix multiplication formula**, even when all 44 factors on the other two axes vary independently. The earlier slice tests excluded 6,893 lists. The seven certificates here complete this finite family. An unrestricted 22-product formula can have a different list of first factors. [Earlier tests and enumeration](fixed-factor-lists.md)

| Source | Fixed axis | Deleted product | Sum of ranks for each probe | Certificate |
| ---: | ---: | ---: | --- | --- |
| 73 | 1 | 5 | 26 | Target rank 27 |
| 73 | 1 | 21 | 26 | Target rank 27 |
| 73 | 1 | 22 | 26 | Target rank 27 |
| 85 | 2 | 19 | 27, 27 | 3 incompatible equations for retained product 13 |
| 85 | 2 | 20 | 27, 27, 27 | 5 incompatible equations for retained product 15 |
| 85 | 2 | 22 | 27, 27, 27 | 3 incompatible equations for retained product 7 |
| 86 | 2 | 0 | 26 | Target rank 27 |

Source, axis and deletion indices follow the flattened corpus. The retained products in the last column are numbered from zero after deletion. The certificate for source 85, deletion 22 records three saturated probes. Its final linear combination uses the last two.

## The substitution

Let each retained form be normalized to a primitive integer vector \(a_t\). Rescaling a nonzero rational vector can be absorbed into one of its free factors. By cyclic symmetry of \(\operatorname{tr}(ABC)\) and reordering the free indices, the target at a scalar matrix \(H\) is three copies of \(H\). Replace each scalar input \(H_{ij}\) by a fixed rational \(3\times3\) matrix \(L_{ij}\). The resulting target is three copies of the \(9\times9\) block matrix \(W=(L_{ij})_{i,j}\). Every certificate supplies an inverse of \(W\), so the amplified target has rank 27.

The contribution of product \(t\) is the Kronecker product of an unknown outer product and the known small matrix \(D_t=\sum_{ij}(a_t)_{ij}L_{ij}\). Its rank is at most \(\operatorname{rank}D_t\). If the sum of these ranks is 26, the target cannot be reached.

## What equality forces

Suppose \(\sum_t\operatorname{rank}D_t=27\). Split each \(D_t\) into exactly its rank-many column–row products \(u_s v_s\), and write \(t(s)\) for the owner of each slot. A putative completion gives a factorization \(PQ\) of the 27-dimensional invertible target using exactly 27 intermediate coordinates. With \(G=W^{-1}\), this forces

\[
Q\,\operatorname{blockdiag}(G,G,G)\,P=I_{27}.
\]

For slots \(s,r\) of the same term \(t\), the corresponding entry gives a linear equation in just nine shared unknowns \(m_t(x,y)=\sum_\mu b_t(x,\mu)c_t(y,\mu)\). Writing \(G_{yx}\) for its \(3\times3\) block with block indices \(y,x\), the equation is

\[
\sum_{x,y} (v_s G_{yx}u_r)\,m_t(x,y)=\delta_{sr}.
\]

Different probes share the same \(m_t\). The three source-85 certificates give rational weights for slot equations such that the weighted coefficients of all nine entries vanish and the weighted right-hand side equals one. This would force \(0=1\).

## Verification

Lean 4.19 verifies the four rank contradictions and the three inconsistent systems as named theorems ruling out rational completions. The finite data include each retained list, block matrix and inverse, outer-product splitting, and the contradiction weights when necessary. All seven calculations use kernel reduction. Each theorem prints only `propext`, `Classical.choice` and `Quot.sound`. The previous 6,893 exclusions have their own verification record. [General proof](MatrixProbe.lean) · [Seven certificates](MatrixProbeCertificates.lean) · [Prior verification](fixed-factor-lists.md)

The independent Python replay checks the corpus digest, all 729 coefficients of each of the three source formulas and agreement with every listed fixed factor. It recomputes the small matrix ranks from the published probe matrices. For the saturated cases it constructs the equivalent equations \(D_t (\sum_{x,y}G_{yx}m_t(x,y))D_t=D_t\) and verifies inconsistency by exact augmented-matrix rank in SymPy. [Replay](check_matrix_probes.py)

From the repository root, with Lean 4.19 and its matching mathlib installed, run

```sh
mkdir -p .lake/build/lib/lean/proofs/MatrixMultiplicationRank
lake env lean -o .lake/build/lib/lean/proofs/MatrixMultiplicationRank/MatrixProbe.olean proofs/MatrixMultiplicationRank/MatrixProbe.lean
lake env lean proofs/MatrixMultiplicationRank/MatrixProbeCertificates.lean
python proofs/MatrixMultiplicationRank/check_matrix_probes.py /absolute/path/to/all_schemes.txt
```
