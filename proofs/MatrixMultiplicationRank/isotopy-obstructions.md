# Marked summands that remain nonintegral at two

For 3,785 of the 62,029 formulas in Andrew Perminov's dataset, some marked summand has a tensor coordinate with even reduced denominator after **every** invertible rational basis change of the form

$$
(A,B,C)\longmapsto(PAQ^{-1},QBU^{-1},UCP^{-1}).
$$

Here each summand has a scalar weight $w$ and coefficient matrices $A,B,C$. The weighted cycle matrix $H=wABC$ changes to $PHP^{-1}$. Its trace and characteristic polynomial are therefore invariant. If every tensor coordinate $w A_{ij}B_{k\ell}C_{mn}$ is integral at two, then each entry of $H$ is also integral at two, since it is a sum of such coordinates. Consequently all coefficients of its characteristic polynomial have odd reduced denominator. A pole in one invariant rules out simultaneous integralization of that formula by the displayed changes of basis. Rescaling the three factors of a term while preserving their weighted tensor has no effect on the test.

| Corpus outcome | Formulas |
| --- | ---: |
| Every original summand integral at two | 44,126 |
| Some summand has a pole, and all tested cycle coefficients are integral | 14,118 |
| At least one marked trace has a pole | 3,443 |
| Traces are integral, and a higher characteristic coefficient has a pole | 342 |

The 3,785 exclusions combine the last two rows. The test gives a necessary condition. Integral invariant values leave the existence of a basis change undecided. This computation concerns isotopies of particular 23-product formulas. The unrestricted rational rank-22 problem remains open.

The self-contained Lean file proves the general conjugation and subring results and instantiates them on two explicit examples. Scheme and term indices start at zero. In scheme 218, term 14 has trace $3/2$. In scheme 701, term 21 has trace $1$ and characteristic polynomial $X^3-X^2+X/4$. Lean verifies all 729 rational coefficients of each formula, as well as the concrete obstructions `scheme218_not_integralizable` and `scheme701_not_integralizable`. The two exhaustive integer identities use kernel `decide`. The printed axiom reports use only Lean's standard axioms.

The independent Python audit recomputes all **45,219,141** rational tensor coefficients in the full corpus after exact denominator clearing. It checks bounds for the integer matrix arithmetic, obtains the second characteristic coefficient from the trace of the square, and compares the two embedded Lean factor tables against the corresponding source summands. The corpus-wide counts are external computations. [Perminov's dataset](https://github.com/dronperminov/rank23_3x3_dataset)

## Reproduction

With a Lean and mathlib 4.19.0 project, run `lake env lean /absolute/path/to/IsotopyObstructions.lean`. To run the independent audit with Python and NumPy, use `python /absolute/path/to/audit.py /absolute/path/to/all_schemes.txt`. The expected flattened corpus SHA-256 is `53cf5799fd313af4cf811f40f349d5e0baa3244a4d7e67f8d78e2faaa4731561`. The Lean file and audit script should be in the same directory.

[Reproduction package](replays/isotopy-obstructions.tar.gz). SHA-256 `bfdd1f27afe1818968c65aced3f1172c73aab5b85e05c651529befaf3976d315`.
