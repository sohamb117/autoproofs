# autoproofs

Lean 4 proofs for three conjectures about integer digits, plus eleven graph conjectures from *Written on the Wall II* and the research literature. The 2011 paper and the catalogue sometimes place a factor outside or inside a floor. Both versions are formalized where this occurs.

## Digit rearrangements and reverse multiplication

| Paper | Result | Lean entry points |
|---|---|---|
| Takahashi et al. (2023), Conjecture 8 | Global attraction to the stated fixed point at even widths and the stated two-cycle at odd widths, for every nonconstant binary word of width at least six | `BinaryKaprekar.permutation_even`, `BinaryKaprekar.permutation_odd` |
| Kendrick (2015), Conjecture 39 | Isomorphism to the nine-vertex Young graph $Y(8,5)$ for every $n\ge3$ | `Young39.conjecture39` |
| Kendrick (2015), Conjecture 41 | Isomorphism to the eleven-vertex Young graph $Y(36,10)$ for every $n\ge2$ | `Young41.conjecture41` |

All three use the namespace `Autoproofs`. The proof notes include the carry graphs, a prior result on the binary fixed point, and the search for previous resolutions. [Proofs and sources](NON_GRAFFITI.md)

## Written on the Wall II and related graph conjectures

| Problem | Result | Lean module |
|---|---|---|
| 157 | Proved for every choice of root, with a strict bound when the outer layer contains an edge | `Leaves` |
| 138 | Refuted by a 19-vertex tree with a unique maximum independent set | `DoubleFork` |
| 161 | Proved by bounding the local independence number of the complement by the spanning-tree leaf number | `ComplementLeaves` |
| 162 | Proved by finding a spanning tree in which every vertex with a clique neighborhood is a leaf, whenever the graph has a pendant | `Simplicial` |
| 169 | Proved for graphs of order at least two. With degree-one leaves the one-vertex graph refutes the unrestricted statement | `EvenLeaves` |
| 310 | Proved a pointwise bound at every vertex by charging three units of distance to each nonroot internal vertex | `Transmission` |
| 320 | Proved from a structural description of graphs attaining the distance condition | `Parity` |
| 321 | Proved by bounding the order by six and checking all graphs of orders two through six | `Eccentricity` |
| 326 | Proved that the hypothesis forces the graph to be the triangle | `DegreeTwo` |
| 2011 Conjecture 2.3 / 422a | Refuted by a 63-vertex Fano-plane construction | `Fano` |
| 2011 Conjecture 2.7 / 422c | Refuted by the same graph | `Fano` |

Two additional Lean developments have earlier public resolutions. The live catalogue credits Ryan Halper with a November 20, 2026 counterexample to #328. A July 2026 worklog by Siddhant Dubey proves #426. The archive includes our witnesses or arguments in `UniversalJoin.lean` and `Neighborhood.lean` and excludes both from the eleven.

## Reproducing the checks

With Elan installed and this directory as the current directory, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The toolchain and dependency revisions are pinned. The first command downloads precompiled mathlib dependencies. The build checks the theorems. The audit prints their axiom dependencies. `python3 scripts/generate_atlas.py` regenerates the finite certificates for #321 using the Python standard library. The generated Lean proofs check those certificates. Python is unnecessary for a normal build.

[Proofs and constructions](PROOFS.md) · [Sources and priority checks](SOURCES.md)
