# Rank-23 corpus replay checkpoint

The public input is the Perminov 3×3 rank-23 corpus at https://github.com/dronperminov/rank23_3x3_dataset (arXiv:2611.31155). The prior run verified 62,029 exact rank-23 formula identities, with 729 rational tensor entries per scheme. The original dataset tarball had SHA-256 `9c4f3f5b134fa1a9da87bfcc139456e67f722ea392afbe061ef0d57330b435a9`. Concatenated corpus text had SHA-256 `53cf5799fd313af4cf811f40f349d5e0baa3244a4d7e67f8d78e2faaa4731561`.

| Earlier completed replay | Counts and coverage |
| --- | --- |
| Five-term subsums, exact complex border rank five | All 2,087,213,821. First ordinary minor 2,084,371,720; Koszul tests 2,355,066 and 485,201; further ordinary minor 1,452; degree-six alternating contraction 382. Native Lean replay passed all 382 on the second run. Independently, 189 distinct kernel-checked square witnesses covered those 382 for exact rank. |
| Six-term subsums, exact complex rank six | All 6,261,641,463. First ordinary minor 6,192,462,338; Koszul 69,130,341; further ordinary minor 16,246; quadratic slice-space obstruction 32,538. All 63 native-Lean replay segments matched independently implemented C++ counts category by category. Native Lean over exact integers checked all 32,538 final witnesses. The first three groups also exclude complex border rank five. The fourth establishes exact rank six. |
| Seven-term subsums, exact complex rank seven | Exactly 7,779 selected seven-sets, deduplicated by scheme and indices, obtained by adjoining one absent term to a six-term exceptional case and requiring all three factor-vector spaces to have dimension at most five. Of these, 7,221 admitted two-direction isolation, 271 one substitution plus an 11×11 Koszul minor, 285 one substitution plus a quadratic slice obstruction, and 2 two substitutions plus a 9×9 Koszul minor. The native Lean computation checked all 7,779 and an independent selector matched the index byte-for-byte. |

The nonzero quadratic witness over the rationals transfers to the complex numbers. Every simple matrix has all its 2×2 minors zero. If a nonzero linear form L has L² in the linear span of the slice-matrix minors, every simple slice lies in the proper hyperplane defined by L. A concise five-dimensional slice space of a tensor of rank at most five would have a basis of simple matrices. This proves the six-term exact-rank lower bound. For the 382 hard five-term cases, the alternating certificate supplies the border-rank lower bound.

The full corpus enumeration was a compiled native Lean computation on external files. The individual general lemmas and previously generated symbolic identities separately passed the Lean kernel. The unrestricted 3×3 rank question is open. No rank-22 construction was obtained.

## One fully reproducible exceptional case

All indices are zero-based. Take scheme 28 and terms 0, 1, 2, 7, 15, 20, in the concatenated archive. The current replay verified the public archive and the concatenated text against both digests above. Run the standard-library helper `python3 example_square.py all_schemes.txt` to recover all 16 entries of the five-dimensional matrix slice parametrization from these factors. The obstruction is the polynomial identity

$$
x_3^2 = \det M_{(0,2),(0,3)} + \det M_{(0,3),(0,3)}.
$$

`Example28.lean` verifies the identity, injectivity of the slice parametrization, vanishing of $x_3$ on every rank-one slice, and existence of a slice with $x_3\ne0$. `SliceObstruction.lean` proves the general implication for a concise five-dimensional slice space. These two files and the general ordinary, Koszul, and substitution lemmas were rechecked with Lean 4.19 in the current workspace.

## What survives

The available recovered Lean files contain the previously checked general algebraic arguments. Their source was recovered from the earlier execution transcript. Source for the complete previous native enumeration, the per-case witness ledgers, the kernel-generated file with the 189 identities, and the original archives did not survive the scratch reset as files. A digest identifies prior bytes and does not replace them. This checkpoint does not itself replay the corpus counts.

| Previous artifact | SHA-256 |
| --- | --- |
| Five and continuous-family source bundle | `58442c9353feba1c4b8e67d4556fd343bb09ebc57d31a23ec24e243cde215407` |
| Six-term replay bundle | `84012b5c8779afee546a941b8d2f99b47ecb080008995456a51b1f6d9ed7e31b` |
| Seven-term replay bundle | `e4823fc8a18560e31b14bf0557e2a46946e2721ece3592f759e8b4a2ed55aab8` |
| Six-term residual index | `e7764ec41d80b155c0ca64ebf8f68d092e8076faebf671d502767ca602245d26` |
| Six-term square witness ledger | `d33970431f34be24a2d95f543b6006a4d51711803278e330b287f5b55453c596` |
| Seven-term index | `4a8c472361473ec6c638f7a29ee31a1b6ba9772baac36ee749c8419c60c21be4` |
| Seven-term witness ledger | `daebe2227905eff847a402d05d3c033ad54882d8578a74b89cc9d7d8c9dcf853` |

## Rational exchange and plane search

For zero-based scheme 3060, `exchange3060.py` replaces terms 2, 11, 15, 21, and 22 and checks all 729 tensor coordinates over the rationals. Run `python3 exchange3060.py all_schemes.txt /tmp/ExchangeProduct.lean` with the corpus text identified above. The regenerated Lean source has SHA-256 `88ab661a6c834afeefcfd139d0f3b2ccf769d64b22204b199d9931bf3742c098`. The file `ExchangeProduct.lean` verifies the nine output identities after clearing denominators.

A separate finite-field screen groups terms by input factors lying in a common plane and looks for output dependencies within the resulting components. To repeat it, compile `pencil_components.cpp` with `c++ -O3 -std=c++17` and pass the corpus text path as the argument. Across the 62,029 tested schemes, the program reported 47 components of size five, ten of size six, and zero candidates for this move modulo 1009.
