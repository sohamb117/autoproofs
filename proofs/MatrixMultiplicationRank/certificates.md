# Certificates for selected subsums of 3 × 3 matrix multiplication

These are local results about subsums of known 23-product formulas. The unrestricted 22-product problem over the rationals remains open.

| Input | Verified conclusion | Files |
| --- | --- | --- |
| 49 particular nine-product subsums | Each has complex border rank exactly nine. The list includes the 24 subsums covered by the earlier ordinary-rank proof and 25 additional subsums. | [Rank and closure lemmas](KoszulBound.lean), [49 concrete certificates](KoszulCertificates.lean), [full replay and source data](replays/matrix-rank-49-border-certificates.tar.gz) |
| 212 particular subsums of length nine, ten or eleven | Each has its original length as exact tensor rank over both F₂ and F₃. For each of these integral tensors, any one-product-shorter rational formula must have a common coefficient denominator divisible by six. | [General theorems](FibreCriterion.lean), [binary replay](FiniteFibreReplay.lean), [ternary replay](TernaryFibreReplay.lean), [full replay and source data](replays/finite-field-fibre-replay.tar.gz) |

For the first result, a simple tensor contributes at most three to the rank of the selected exterior flattening. Eight products give a matrix of rank at most 24. In each of the 49 cases a selected 25-by-25 minor has nonzero integer determinant. Continuity extends the obstruction to limits of eight-product formulas, and the nine original products give the upper bound. `KoszulCertificates.all_outside` proves the closure obstruction for the embedded input data. Lean's kernel checks the general argument, and `native_decide` checks the 49 projected tensors and scaled integer inverses. The case theorem consequently includes `Lean.ofReduceBool` among its axioms. Two independent integer calculations also verified the determinants.

For the second result, seven general theorems are kernel-checked. Executable Lean programs enumerate the individual cases natively. The binary replay considered 403,252 projective rank-one matrices, and the ternary replay considered 10,022,102. Each excluded shortening for all 212 listed subsums. Independent C++ programs check the same inputs. The archive documents the exact quotient-space criterion and the scope of this computational verification.

Both archives contain reproduction instructions for Lean and mathlib v4.19.0. The following checksums identify the complete packages.

```text
9e46d95fbdd3e5e21f09ccdbcd868f4520f77736ca2d6ace6128220b27632e89  matrix-rank-49-border-certificates.tar.gz
7514b68654601bc6d5c71313aefc9f01ec73683da3c8c22811321c30e2f3c113  finite-field-fibre-replay.tar.gz
```

The inputs come from Andrew Perminov's public dataset of 62,029 rank-23 schemes. Reproduction uses the archive digest and exact term indices recorded in the packages. [Corpus and paper](https://github.com/dronperminov/rank23_3x3_dataset)

## Searches for a full 22-product formula

A separate search lets one whole factor vary over the rationals in each of the 22 retained products. Exact linear branching covered all 13,800 ways to drop one term from 600 source schemes, including every choice of varying axes. An extension allowing two factors to vary in one exceptional term tested 1,760 deletion choices in 80 setups over the rationals. Both searches finished without finding a 22-product formula. A positive control recovered a known 23-product formula from a 24-product input and verified all 729 coefficients.

The Lean module proves the interpolation and deletion criteria over fields and a fixed-entry obstruction for residual matrices of rank one. The archive includes the exact Python-FLINT and finite-field searches, the complete-formula interpolation and walk experiments, their verification levels, and reproduction instructions. Its SHA-256 is `b706ea3107ce1a7f818ad75db69cf34d95828148e2bb0cb0279f73a5a9380cf3`. [Lean module](WholeInterpolation.lean) · [Search replay](replays/matrix-rank-whole-tensor-search.tar.gz)

The [two-product replacement search and dyadic residue study](dyadic-and-pair-core.md) records a characteristic-zero exclusion for all 329,560,077 deletion-and-pair choices in the corpus, together with a kernel-checked necessary condition on rational formulas with exactly two 2-adic poles.

| Follow-up | Verified scope |
| --- | --- |
| [Three-product replacements](three-product-core.md) | All 9,067,520 marked triples in 256 selected formulas fail. The replacement core may have complex border rank three. |
| [Three equal 2-adic poles](three-poles.md) | The residue is a restriction of three-dimensional square-zero algebra multiplication. All 2,095 eligible corpus examples were checked. |
| [Rational basis changes](isotopy-obstructions.md) | A marked cycle invariant forces a nonintegral tensor coordinate at two under every indicated rational basis change in 3,785 formulas. |

[Fixed factor lists for 100 formulas](fixed-factor-lists.md) excludes 6,893 of 6,900 lists. Every one of the 44 other factor vectors may vary freely. The seven remaining lists occur in three source formulas.
