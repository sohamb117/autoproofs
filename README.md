# autoproofs

In November 2026, I set out to throw my Codex token budget at solving open problems in math, largely because I thought it would be fun, and I was not consistently using all my weekly limits. I found a lot of success on some easier ones, but as the problems became harder, I became increasingly focused on Antihydra and other BB(6) problems.

**Note: Much of the current work in this repository is on Antihydra. We've solved over a dozen open conjectures (all Writing On the Wall, nothing insane) but Antihydra is developing in a very interesting trajectory.**

---
One row per conjecture. Each folder in [proofs/](proofs/) contains the Lean proof, LaTeX source, compiled PDF, and any supporting files.

| Conjecture | Status | Result | Files |
|---|---|---|---|
| [Exact 3×3 matrix multiplication over ℚ](proofs/MatrixMultiplicationRank) | Open · partial result | For every hypothetical 22-product formula, some subset of at most seven terms cannot be made simultaneously integral at 2 in any vertex bases. The obstruction has a certificate using at most 13 characteristic coefficients. | [PDF](proofs/MatrixMultiplicationRank/SevenTermObstruction.pdf) · [TeX](proofs/MatrixMultiplicationRank/SevenTermObstruction.tex) · [Seven-term proof](proofs/MatrixMultiplicationRank/seven-term-obstruction.md) · [Lean components](proofs/MatrixMultiplicationRank/BalancedCycles.lean) · [Checked example](proofs/MatrixMultiplicationRank/BalancedCycleExample.lean) · [Binary cut bounds](proofs/MatrixMultiplicationRank/binary-crossing-cuts.md) · [23-product formula](proofs/MatrixMultiplicationRank/ExchangeProduct.lean) |
| [Antihydra from a blank tape](proofs/Antihydra) | Open · partial result | A halt requires visits at 22,586 distinct queue sizes to the same set of starting residues, of fraction below 2⁻⁴⁰⁸³⁴. Whether seed 8 makes these visits remains open. | [PDF](proofs/Antihydra/proof.pdf) · [LaTeX](proofs/Antihydra/proof.tex) · [Lean](proofs/Antihydra/Proof.lean) · [Finite-precision bound](proofs/Antihydra/Modulus.lean) · [Sparse blocks](proofs/Antihydra/SparseBlockSurvival.pdf) · [Last exits](proofs/Antihydra/GenerationLastExit.pdf) · [Lean residue bound](proofs/Antihydra/GenerationRareResidues.lean) |
| [Lovász–Saks log-rank conjecture](proofs/LogRank) | Open · partial result | Every Boolean matrix embeds in one whose rank is the same over every field, with rank overhead O(r log(r+2)). Protocols restrict to the original matrix. | [PDF](proofs/LogRank/proof.pdf) · [LaTeX](proofs/LogRank/proof.tex) · [Lean](proofs/LogRank/Proof.lean) · [Reduction](proofs/LogRank/UniversalCompletion.lean) |
| [Poisson conjecture over ℂ](proofs/PoissonConjecture)<br>Adjamagbo & van den Essen · [July 2026 note](proofs/PoissonConjecture/original.pdf) | Refuted for n ≥ 3 | An explicit polynomial substitution preserves every canonical bracket and fails to be surjective. The base map has an exact three-point fiber. | [PDF](proofs/PoissonConjecture/proof.pdf) · [LaTeX](proofs/PoissonConjecture/proof.tex) · [Lean](proofs/PoissonConjecture/Proof.lean) |
| [Rule 164 on random input](proofs/Rule164)<br>Fukś & Gómez Soto, §8 | Case proved | The probability of a later cell change decays geometrically. No finite-order linear density recurrence with coefficients rational in the initial bias works for every bias. | [PDF](proofs/Rule164/proof.pdf) · [LaTeX](proofs/Rule164/proof.tex) · [Lean](proofs/Rule164/Proof.lean) |
| [The binary second Kaprekar routine](proofs/BinaryKaprekar)<br>Takahashi et al., Conjecture 8 | Proved | Global attraction to the prescribed fixed point or two-cycle for every nonconstant binary input of width ≥ 6. | [PDF](proofs/BinaryKaprekar/proof.pdf) · [LaTeX](proofs/BinaryKaprekar/proof.tex) · [Lean](proofs/BinaryKaprekar/Proof.lean) |
| [Reverse multiples with quadratic bases](proofs/YoungGraph39)<br>Kendrick, Conjecture 39 | Proved | Isomorphic to the nine-vertex Young graph Y(8, 5) for every n ≥ 3. | [PDF](proofs/YoungGraph39/proof.pdf) · [LaTeX](proofs/YoungGraph39/proof.tex) · [Lean](proofs/YoungGraph39/Proof.lean) |
| [Reverse multiples with linear bases](proofs/YoungGraph41)<br>Kendrick, Conjecture 41 | Proved | Isomorphic to the eleven-vertex Young graph Y(36, 10) for every n ≥ 2. | [PDF](proofs/YoungGraph41/proof.pdf) · [LaTeX](proofs/YoungGraph41/proof.tex) · [Lean](proofs/YoungGraph41/Proof.lean) |
| [Leaves on an outer distance layer](proofs/SpanningTreeLeaves)<br>DeLaViña, 157 | Proved | A breadth-first tree gives the leaf bound for every root, with a family attaining the integer bound. | [PDF](proofs/SpanningTreeLeaves/proof.pdf) · [LaTeX](proofs/SpanningTreeLeaves/proof.tex) · [Lean](proofs/SpanningTreeLeaves/Proof.lean) |
| [An induced-path bound for graph squares](proofs/DoubleForkTree)<br>DeLaViña, 138 | Refuted | A 19-vertex tree has longest induced path of order 17. The conjecture requires at least 18. | [PDF](proofs/DoubleForkTree/proof.pdf) · [LaTeX](proofs/DoubleForkTree/proof.tex) · [Lean](proofs/DoubleForkTree/Proof.lean) |
| [Local independence in the complement](proofs/ComplementIndependence)<br>DeLaViña, 161 | Proved | The maximum spanning-tree leaf count bounds local independence in the complement. | [PDF](proofs/ComplementIndependence/proof.pdf) · [LaTeX](proofs/ComplementIndependence/proof.tex) · [Lean](proofs/ComplementIndependence/Proof.lean) |
| [Spanning-tree leaves and local independence](proofs/SimplicialLeaves)<br>DeLaViña, 162 | Proved | In a connected graph with a pendant, one spanning tree has every simplicial vertex as a leaf. | [PDF](proofs/SimplicialLeaves/proof.pdf) · [LaTeX](proofs/SimplicialLeaves/proof.tex) · [Lean](proofs/SimplicialLeaves/Proof.lean) |
| [The spread of even-distance counts](proofs/EvenDistanceSpread)<br>DeLaViña, 169 | Refuted as stated | The singleton is a counterexample with degree-one leaves. The bound holds for every connected graph of order ≥ 2. | [PDF](proofs/EvenDistanceSpread/proof.pdf) · [LaTeX](proofs/EvenDistanceSpread/proof.tex) · [Lean](proofs/EvenDistanceSpread/Proof.lean) |
| [Total domination from distance sums](proofs/TransmissionDomination)<br>DeLaViña, 310 | Proved | The total-domination bound holds at every root. | [PDF](proofs/TransmissionDomination/proof.pdf) · [LaTeX](proofs/TransmissionDomination/proof.tex) · [Lean](proofs/TransmissionDomination/Proof.lean) |
| [Total domination from equality of distance counts](proofs/EvenDistanceDomination)<br>DeLaViña, 320 | Proved | Equality of the two distance statistics forces every minimal total dominating set to have size two. | [PDF](proofs/EvenDistanceDomination/proof.pdf) · [LaTeX](proofs/EvenDistanceDomination/proof.tex) · [Lean](proofs/EvenDistanceDomination/Proof.lean) |
| [Total domination from average eccentricity](proofs/EccentricityDomination)<br>DeLaViña, 321 | Proved | The hypotheses force order ≤ 6. A finite certificate handles the remaining graphs. | [PDF](proofs/EccentricityDomination/proof.pdf) · [LaTeX](proofs/EccentricityDomination/proof.tex) · [Lean](proofs/EccentricityDomination/Proof.lean) |
| [Matchings among degree-two vertices](proofs/DegreeTwoEdges)<br>DeLaViña, 326 | Proved | The matching bound forces the graph to be a triangle. | [PDF](proofs/DegreeTwoEdges/proof.pdf) · [LaTeX](proofs/DegreeTwoEdges/proof.tex) · [Lean](proofs/DegreeTwoEdges/Proof.lean) |
| [Independent domination after deleting maximum-degree vertices](proofs/MaximumDegreeDeletion)<br>DeLaViña, Pepper & Waller, 2.3 (422a) | Refuted | A 63-vertex Fano-plane construction gives independent domination number 3 against a proposed bound of 2. | [PDF](proofs/MaximumDegreeDeletion/proof.pdf) · [LaTeX](proofs/MaximumDegreeDeletion/proof.tex) · [Lean](proofs/MaximumDegreeDeletion/Proof.lean) |
| [Independent domination after deleting high-degree vertices](proofs/LargeDegreeDeletion)<br>DeLaViña, Pepper & Waller, 2.7 (422c) | Refuted | The same 63-vertex construction violates the high-degree deletion bound. | [PDF](proofs/LargeDegreeDeletion/proof.pdf) · [LaTeX](proofs/LargeDegreeDeletion/proof.tex) · [Lean](proofs/LargeDegreeDeletion/Proof.lean) |
| [Four-clique frequencies and total domination](proofs/FourCliqueFrequency)<br>DeLaViña, 328 | Previously refuted | Ryan Halper gave an earlier counterexample. This proof checks a different witness. | [PDF](proofs/FourCliqueFrequency/proof.pdf) · [LaTeX](proofs/FourCliqueFrequency/proof.tex) · [Lean](proofs/FourCliqueFrequency/Proof.lean) |
| [Domination on a union of neighborhoods](proofs/NeighborhoodDomination)<br>DeLaViña, Pepper & Waller, 3.1 (426) | Previously proved | Siddhant Dubey proved the stated case. This proof extends it to every vertex set. | [PDF](proofs/NeighborhoodDomination/proof.pdf) · [LaTeX](proofs/NeighborhoodDomination/proof.tex) · [Lean](proofs/NeighborhoodDomination/Proof.lean) |


<details>
<summary>Reproduce the proofs</summary>

With the pinned Lean toolchain installed, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

Run `latexmk -pdf proof.tex` inside a conjecture folder to rebuild its PDF. The [finite graph certificate generator](proofs/EccentricityDomination/generate_atlas.py) reproduces the certificates for conjecture 321.

</details>
