# autoproofs

Lean-verified proofs and counterexamples. Add each result as one row here and one descriptively named folder under `conjectures/`. Keep its Lean proof, LaTeX source, PDF, and supporting files together.

| Problem | Source | Result | Proof |
|---|---|---|---|
| [Rule 164 on random input](conjectures/Rule164) | Fukś & Gómez Soto, §8 | Geometric fixation bound and no uniform linear density recurrence | [Lean](conjectures/Rule164/Proof.lean) · [TeX](conjectures/Rule164/proof.tex) · [PDF](conjectures/Rule164/proof.pdf) |
| [The binary second Kaprekar routine](conjectures/BinaryKaprekar) | Takahashi et al., Conjecture 8 | Proved for all widths at least six | [Lean](conjectures/BinaryKaprekar/Proof.lean) · [TeX](conjectures/BinaryKaprekar/proof.tex) · [PDF](conjectures/BinaryKaprekar/proof.pdf) |
| [Reverse multiples with quadratic bases](conjectures/YoungGraph39) | Kendrick, Conjecture 39 | Proved for every n ≥ 3 | [Lean](conjectures/YoungGraph39/Proof.lean) · [TeX](conjectures/YoungGraph39/proof.tex) · [PDF](conjectures/YoungGraph39/proof.pdf) |
| [Reverse multiples with linear bases](conjectures/YoungGraph41) | Kendrick, Conjecture 41 | Proved for every n ≥ 2 | [Lean](conjectures/YoungGraph41/Proof.lean) · [TeX](conjectures/YoungGraph41/proof.tex) · [PDF](conjectures/YoungGraph41/proof.pdf) |
| [Leaves on an outer distance layer](conjectures/SpanningTreeLeaves) | DeLaViña, 157 | Proved with a sharp integer bound | [Lean](conjectures/SpanningTreeLeaves/Proof.lean) · [TeX](conjectures/SpanningTreeLeaves/proof.tex) · [PDF](conjectures/SpanningTreeLeaves/proof.pdf) |
| [An induced-path bound for graph squares](conjectures/DoubleForkTree) | DeLaViña, 138 | Refuted by a 19-vertex tree | [Lean](conjectures/DoubleForkTree/Proof.lean) · [TeX](conjectures/DoubleForkTree/proof.tex) · [PDF](conjectures/DoubleForkTree/proof.pdf) |
| [Local independence in the complement](conjectures/ComplementIndependence) | DeLaViña, 161 | Proved | [Lean](conjectures/ComplementIndependence/Proof.lean) · [TeX](conjectures/ComplementIndependence/proof.tex) · [PDF](conjectures/ComplementIndependence/proof.pdf) |
| [Spanning-tree leaves and local independence](conjectures/SimplicialLeaves) | DeLaViña, 162 | Proved | [Lean](conjectures/SimplicialLeaves/Proof.lean) · [TeX](conjectures/SimplicialLeaves/proof.tex) · [PDF](conjectures/SimplicialLeaves/proof.pdf) |
| [The spread of even-distance counts](conjectures/EvenDistanceSpread) | DeLaViña, 169 | Proved for order ≥ 2. The singleton is a counterexample | [Lean](conjectures/EvenDistanceSpread/Proof.lean) · [TeX](conjectures/EvenDistanceSpread/proof.tex) · [PDF](conjectures/EvenDistanceSpread/proof.pdf) |
| [Total domination from distance sums](conjectures/TransmissionDomination) | DeLaViña, 310 | Proved at every root | [Lean](conjectures/TransmissionDomination/Proof.lean) · [TeX](conjectures/TransmissionDomination/proof.tex) · [PDF](conjectures/TransmissionDomination/proof.pdf) |
| [Total domination from equality of distance counts](conjectures/EvenDistanceDomination) | DeLaViña, 320 | Proved | [Lean](conjectures/EvenDistanceDomination/Proof.lean) · [TeX](conjectures/EvenDistanceDomination/proof.tex) · [PDF](conjectures/EvenDistanceDomination/proof.pdf) |
| [Total domination from average eccentricity](conjectures/EccentricityDomination) | DeLaViña, 321 | Proved by reduction to at most six vertices | [Lean](conjectures/EccentricityDomination/Proof.lean) · [TeX](conjectures/EccentricityDomination/proof.tex) · [PDF](conjectures/EccentricityDomination/proof.pdf) |
| [Matchings among degree-two vertices](conjectures/DegreeTwoEdges) | DeLaViña, 326 | Proved. The hypotheses force a triangle | [Lean](conjectures/DegreeTwoEdges/Proof.lean) · [TeX](conjectures/DegreeTwoEdges/proof.tex) · [PDF](conjectures/DegreeTwoEdges/proof.pdf) |
| [Independent domination after deleting maximum-degree vertices](conjectures/MaximumDegreeDeletion) | DeLaViña, Pepper & Waller, 2.3 (422a) | Refuted by a 63-vertex graph | [Lean](conjectures/MaximumDegreeDeletion/Proof.lean) · [TeX](conjectures/MaximumDegreeDeletion/proof.tex) · [PDF](conjectures/MaximumDegreeDeletion/proof.pdf) |
| [Independent domination after deleting high-degree vertices](conjectures/LargeDegreeDeletion) | DeLaViña, Pepper & Waller, 2.7 (422c) | Refuted by the same 63-vertex graph | [Lean](conjectures/LargeDegreeDeletion/Proof.lean) · [TeX](conjectures/LargeDegreeDeletion/proof.tex) · [PDF](conjectures/LargeDegreeDeletion/proof.pdf) |
| [Four-clique frequencies and total domination](conjectures/FourCliqueFrequency) | DeLaViña, 328 | Previously refuted by Ryan Halper. Alternative witness | [Lean](conjectures/FourCliqueFrequency/Proof.lean) · [TeX](conjectures/FourCliqueFrequency/proof.tex) · [PDF](conjectures/FourCliqueFrequency/proof.pdf) |
| [Domination on a union of neighborhoods](conjectures/NeighborhoodDomination) | DeLaViña, Pepper & Waller, 3.1 (426) | Previously proved by Siddhant Dubey. Generalization | [Lean](conjectures/NeighborhoodDomination/Proof.lean) · [TeX](conjectures/NeighborhoodDomination/proof.tex) · [PDF](conjectures/NeighborhoodDomination/proof.pdf) |

The five medium selections are 161, 162, 169, 310, and 320. The five higher-difficulty selections are 138, 321, 326, 422a, and 422c. The last two share a counterexample. These are project difficulty assessments. Each write-up cites the original question and relevant prior work.

## Verify

With the pinned Lean toolchain installed, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

To rebuild a paper, run `latexmk -pdf proof.tex` in its folder. The optional `generate_atlas.py` in `conjectures/EccentricityDomination/` regenerates the finite graph certificates.
