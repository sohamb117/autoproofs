# Fixed factor lists for the first hundred formulas

Start with any one of the first 100 formulas in the zero-based Perminov corpus. Delete one product and keep the remaining 22 factors on one of the three axes. Allow **all forty-four factors on the other two axes to vary arbitrarily**. This experiment concerns 100 × 3 × 23 = 6,900 lists. Exact necessary conditions exclude **6,893** of them over every characteristic-zero extension field. In 97 of the 100 source formulas, every deletion and every choice of fixed axis is excluded.

| Surviving source | Fixed axis (zero-based) | Deleted product indices (zero-based) |
| ---: | ---: | --- |
| 73 | 1 | 5, 21, 22 |
| 85 | 2 | 19, 20, 22 |
| 86 | 2 | 0 |

The seven lists in the table survived this first round. A subsequent matrix-valued test excluded all seven over the rationals, bringing the total to **6,900 of 6,900**. The unrestricted rational rank remains open. [Complete fixed-list certificates](matrix-probes.md)

## Slice inequalities

For fixed input factors aₜ, any completion has a matrix slice of the form S(H) = B diag(aₜ(H)) C with B and C independent of H. For trace(ABC), S(H) is, after reordering indices, three copies of the transpose of H. Thus S(H) has rank 3 rank(H). A contraction with m possible nonzero terms cannot have rank exceeding m. At equality, the columns of B and rows of C belonging to the active terms must lie in the column and row spaces of the target slice. With just one excess term, at least one of these two inclusions still holds simultaneously for all active terms. This follows from Sylvester's rank inequality. Restricting output rows and columns gives further instances.

For a regular input pencil consider an input where the rank of S is n₀ and a second input where e of the m factor forms on the pencil vanish. The second slice has rank at least 2n₀−m−e. The test uses both rational singular members and singular members over algebraic extensions. [Lean proof of the pencil and near-equality inequalities](PencilRank.lean)

For a saturated slice, write G for a generalized inverse of its target and hₜ for the active nonzero scalar factors. Then C G B on the active terms is diagonal with entries 1/hₜ. Contracting the middle index gives affine equations for the 3×3 matrices formed from each pair of unknown factors. For every projected rank or space exclusion, the native solver either uses an exact rank inequality or verifies a rationally reconstructed witness against the integer equations. [Lean proof for square and rectangular slices](SaturatedSlice.lean)

The final test also uses ordered pairs of different products. For a reflexive G, the matrix F = C G B satisfies F = F diag(hₜ) F. A known zero or diagonal entry on one saturated slice can therefore force another entry through a different slice. The cross-moment stage used rational arithmetic and checked the same identities on intact 23-product control formulas.

## Reproduction

| Stage | Lists remaining |
| --- | ---: |
| All pinned lists | 6,900 |
| Scalar contractions and input pencils | 1,116 |
| Projected saturation, rank disjunctions and affine moments | 17 |
| Additional rational input normals and the same projected tests | 9 |
| Ordered cross moments | 7 |

The archive contains the source, each stage's per-case ledger, the seven remaining triples and reproduction instructions. The corpus SHA-256 is `53cf5799fd313af4cf811f40f349d5e0baa3244a4d7e67f8d78e2faaa4731561`. No branch reached the search budget. The general inequalities and saturation identities were checked in Lean 4.19. The individual finite computations are exact external Python and C++ replays. [Reproduction package](replays/fixed-factor-lists.tar.gz) · [Dataset](https://github.com/dronperminov/rank23_3x3_dataset)

From the archive root, run `bash reproduce.sh /absolute/path/to/all_schemes.txt` with a C++17 compiler, Python, NumPy, and python-flint 0.9.0. The full rerun reproduced all archived stage ledgers byte-for-byte. The C++ builds enable signed-overflow trapping. Signed integer witnesses that fail rational reconstruction leave a case eligible for subsequent tests.

Archive SHA-256: `b0abf6f20f48c1fcd68be8a27fd190efa2a13010a7625a1bcd2e7a764a032f97`.
