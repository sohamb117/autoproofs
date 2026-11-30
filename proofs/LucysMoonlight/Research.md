# Lucy's Moonlight — active proof search

**Unresolved.** Neither a halting proof nor a nonhalting proof is established.
The target is the actual blank-tape machine, not an arbitrary starting state
of its arithmetic reduction. All numerical step counts below are macro steps
unless explicitly stated otherwise.

## Certified starting point

`Proof.lean` proves the known fourth checkpoint after 6,822 transitions and
the lower bound `6822 + 4 * 10^2901` on any arithmetic halting time. The
2,902-digit counter is stored exactly in Lean and `checkpoints.json`.
The finite evaluation uses `decide +kernel`; no native-evaluation axiom is
used. `Machine.lean` ports the upstream symbolic Turing-machine reduction
to core Lean 4.19, preserving its licenses and pinned provenance.
`MachineBridge.lean` proves `actualMachine_halts_iff`: the explicit
six-state machine on the all-zero tape halts exactly when the existing
`Halts` predicate holds. This establishes the correspondence, not either
side of the equivalence. `MachineBounds.lean` retains the positive raw
step count of every macro rule and proves that any actual machine
halting time exceeds `6824 + 4 * 10^2901`.

`Structure.lean` adds kernel-checked identities for the main orbit and resets.
Put `n = b/2` during the main phase. From every checkpoint the same sequence
starts at `n = 4` and follows

```
F(3q)   = 8q + 3     cost 1
F(3q+1) = 8q + 11    cost 2
F(3q+2) = 8q + 12    cost 2
```

The cost is subtracted from the first counter. Let `w_j` be the cumulative
cost before step `j`. A checkpoint with first counter `a` halts in its main
phase exactly when `a = w_j + 1` and `n_j % 3 = 2`. Reaching `a = w_j`
instead enters the zero-counter boundary. This weighted-index description
is used by the experiments; the full characterization is not yet a Lean
theorem in this branch.

The new formal identities include:

- **Direct reset:** at either direct reset boundary, `2*a_new + 3 = F(n)`.
  Thus a reset parameter is related to the next value of the universal
  orbit, rather than being an independent input.
- **Reset after a zero step:** `a_new % 16 = 14`. This is only a necessary
  condition. It does not classify what happens in the following phase.
- **Balanced normalization:** write `x = n+4`. Then `R(3q) = 8q` and
  `R(3q-1) = R(3q+1) = 8q-1` on the positive domain. In balanced ternary,
  `x = 3q+d`, the next value is `8q-|d|`. The cost is one for `d=+1` and
  two otherwise.
- **Exact residue precision:** `F^k(n + 3^k*t) = F^k(n) + 8^k*t`.
  This supports finite block tables but does not remove their exponential
  size as the block length grows.
- **Contracting inverse:** the balanced map is injective on its image
  `x % 8 in {0,7}` and has an explicit inverse there. The main cost is one
  precisely when the next normalized counter is `15` or `39 mod 64`.
  This verifies the rank of a supplied endpoint, but does not supply the
  endpoint at an enormous prescribed rank.

## Exact search tools

`search.py` implements the complete published two-counter recurrence. It
has explicit step and integer-size budgets. Its optional same-residue
batching is mathematically exact but slower in the measured Python runs.

`blocks.py` explores only the unrestricted main map. A table with `3^k`
entries gives `F^k(n)` and the consumed cost using one division by `3^k`
and a binary shift. At `k=12`, measured runs were about ten times faster
than ordinary iteration. This is useful for testing proposed structure;
it cannot traverse the known next phase, whose cost exceeds `10^2901`.
The table routine itself is tested, not extracted from Lean.

```
lake build proofs.LucysMoonlight.ZeroPhase proofs.LucysMoonlight.MachineBounds
lake env lean proofs/LucysMoonlight/Audit.lean
python -m unittest discover -s proofs/LucysMoonlight -p 'test_*.py'
python proofs/LucysMoonlight/search.py --verify proofs/LucysMoonlight/checkpoints.json
python proofs/LucysMoonlight/blocks.py --target-cost 11292 --steps 10000
python proofs/LucysMoonlight/experiments.py --verify proofs/LucysMoonlight/experiments.json
```

The 11292-cost query reaches its main-phase zero boundary after 6,807 main
transitions. Four subsequent macro transitions reach the large checkpoint.
No budget or size limit is interpreted as a nonhalting result.

`main_recursive.c` improves the block approach by recursively evaluating
the low remainder in two halves, using the same exact affine identity.
It requires GCC and GMP. `test_main_probe.py` cross-checks its endpoints,
costs, boundaries, and budgets against the Python implementation.
`main_probe_results.json` records three larger probes and their binary
hashes and reproduction commands. Cooperative time limits discard an
unfinished query and retain the last completed state.

The larger probes start at the zero-reset successors of **odd** arbitrary
checkpoint parents 23, 25, and 21. They finish after 17,328,122,
46,209,368, and 123,229,040 main transitions respectively, all at another
reset boundary or zero phase. Their parents cannot themselves be reset
checkpoints on the blank-tape orbit, since every reset produces an even
first counter. These computations test a broader hypothesis only.

```
gcc -O3 -Wall -Wextra -Werror -std=c11 -D_POSIX_C_SOURCE=200809L \
  proofs/LucysMoonlight/main_recursive.c -lgmp -o /tmp/moonlight-main
/tmp/moonlight-main 28882142 20000000 /tmp/moonlight-R23.bin 570
sha256sum /tmp/moonlight-R23.bin
```

For eligible even parents, the smallest untested zero-reset image in
this search comes from parent 62 and has first counter
67,911,296,419,318,254. Even that much smaller phase would require an
infeasible full endpoint integer. The divide-and-conquer evaluator
computes a full integer; it is not a compressed proof of that phase.

## Falsified shortcuts and remaining possibilities

`experiments.py` and `experiments.json` preserve bounded, reproducible tests:

- Every residue class attainable by even checkpoint counters, for each
  modulus from 1 through 128, contains both a first-phase halt and a
  completed reset among counters at most 10,000. No such residue class
  alone decides the first-phase outcome for arbitrary even checkpoints.
- `C(12,8)` resets to `C(4232,8)`, whose next main phase halts. Thus being a
  reset output does not generally protect a checkpoint from halting.
- The counter 30 is `14 mod 16` and halts in its main phase. Moreover,
  `C(0,16) -> C(0,45) -> C(30,8)` refutes a blanket claim about all zero-phase
  outputs. The state `C(0,16)` is **not** asserted to be blank-tape reachable
  or to arise from the universal checkpoint orbit.
- A 30,000-symbol main residue prefix rejects all tested prolongable
  fixed-point substitutions directly on its three symbols with image
  lengths at most 16. The analogous weight-word search uses lengths at
  most 32. These results do not exclude larger alphabets or other codings.
- Finite factor counts and sampled subsequence kernels show no small
  automatic description. They do not prove nonautomaticity.

The narrower family of zero resets actually produced by the universal
checkpoint orbit still deserves examination. Small completed examples
alone cannot establish closure. In particular, testing arbitrary states
with the right congruence is not a substitute for testing that family.

## Current structural lead

`ZeroPhase.lean` connects the two types of dynamics exactly. With
`Z(y) = floor(8*y/3)`, for positive `y` not divisible by three,

```
R(5*y - 2) = 5*Z(y) - 2.
```

When `3 | y`, the left side plus seven equals the right side. For `y >= 2`,
the corresponding main cost is two in the first case and one at the exit.
The universal main start `x=8` is the embedded zero start `y=2`; its first
cost-two stretch follows `2 -> 5 -> 13 -> 34 -> 90`, then exits.

More generally, within `x=5*y+s`, a cost-two stretch preserves `s mod 5`
and follows `y -> floor((8*y+s+2)/3)`. A cost-one event changes the class
by minus two modulo five. All these identities are checked in Lean.
Five cost-one events return to the original class, but the intervening
floor maps still depend on the orbit. No induction, invariant, or ranking
argument deciding the particular reset sequence has yet been obtained.

The next theoretical question is whether this coupling restricts zero-reset
outputs from eligible even checkpoints enough to determine their subsequent
phase. Treating every value `14 mod 16` as such an output is already refuted;
neither the congruence nor finite successful probes supply that restriction.

The zero phase itself reduces to `y -> floor(8*y/3)`, exiting when `3 | y`.
The main and zero-phase maps are instances of rational-base arithmetic;
growth, density-zero exceptional sets, or probability-one heuristics do
not settle the specific reachable orbit. Relevant primary literature is
[Lagarias–Sloane, Approximate Squaring, §5](https://arxiv.org/abs/math/0309389),
[Dubickas, On integer sequences generated by linear maps](https://doi.org/10.1017/S0017089508004655),
and [Andrieu–Eliahou–Vivion, rational-base normality](https://arxiv.org/abs/2510.11723v2).
None is being invoked here as a proof that Lucy's Moonlight halts.

Completion requires an argument deciding the specific infinite orbit.
The machine bridge is now checked. The certified lower bound and the
structural identities are preparation for the missing argument, not completion.
