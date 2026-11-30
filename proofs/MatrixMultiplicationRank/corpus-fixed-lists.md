# Fixed-factor exclusions across the 62,029-formula corpus

Delete one of the 23 products of a corpus formula, choose one of its three axes, and retain the corresponding 22 factors. Allow arbitrary rational factors in all 44 positions on the other two axes. Exact tests exclude **2,714,838 of the 4,280,001 indexed lists** (63.43%). They exclude every deletion on 7,717 source axes and all three axes and every deletion for 152 entire source formulas. **1,565,163 indexed lists remain unresolved.** The unrestricted rational rank remains open.

| Evidence accumulated | Excluded lists |
| --- | ---: |
| 9,841 scalar directions | 2,576,203 |
| Add 1,080 matrix-valued probes | 2,576,271 |
| Add row and column space intersections on saturated scalar slices | 2,711,463 |
| Add the complete first hundred sources and symmetry transfers | 2,714,838 |

A corpus index records the source, fixed axis and deletion. Equivalent lists occurring at different indices are counted separately. Retaining one factor axis allows all 22 remaining product matrices on the other axes to change.

## Tests and overlap

The scalar directions are all nonzero ternary \(3\times3\) matrices modulo an overall sign. A retained list with fewer than \(3\operatorname{rank}(H)\) active forms at any such \(H\) is impossible. When the number equals the target rank, every active product must be nonzero. Its left and right vectors must lie in the column and row spaces of each saturated slice on which it is active. If these restrictions force either vector to zero, they contradict that saturation. [Slice-space argument](fixed-factor-lists.md)

The 1,080 matrix probes have invertible \(9\times9\) block matrices. The target rank is 27 for each. Their small-matrix rank sums exclude 128 lists considered alone. Sixty of these already have a scalar rank deficit. [Matrix-valued inequalities and seven Lean certificates](matrix-probes.md)

The 6,900 exclusions from the first hundred sources also transfer to 2,959 indexed lists elsewhere in the corpus. For each of these matches, a signed row permutation, a signed column permutation, an optional transpose, term reordering and independent rational rescalings identify the two fixed lists. The corresponding changes of variables preserve the multiplication tensor, with transpose exchanging the other two axes. Each accepted match compares all 22 primitive rational vectors exactly. Overlap with the directly tested lists leaves 3,375 additional exclusions in the final row of the table.

## Reproduction

The replay checks the corpus SHA-256, recomputes both mask ledgers, verifies every target block determinant using exact integer arithmetic and independently repeats every symmetry comparison. The C++ build traps signed arithmetic overflow. The corpus-level counts come from external exact C++ and Python computations. The four direct and three saturated rational impossibility theorems from the preceding milestone are checked in the Lean 4.19 kernel. [Replay archive](replays/matrix-probe-corpus.tar.gz)

Extract the archive and run `bash reproduce.sh /absolute/path/to/all_schemes.txt output` using a C++17 compiler, Python and python-flint. The mask and symmetry ledgers are written to the output directory. The full SHA-256 values are

| File | SHA-256 |
| --- | --- |
| Archive | `62a59d0fef438b245f182fec9b0db83f49064378d75045121285212ab30e520c` |
| `masks.tsv` | `5e13eb3f2b7cef7f32e6dc300004cb9984d3d3556a075892d773c9116626749a` |
| `orbit.tsv` | `716425911173875d625c58c404f6dad4006a86dbc65bce8e0574a68f98a72d96` |
