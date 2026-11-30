# Lucy's Moonlight — active proof search

**Unresolved.** Neither a halting proof nor a nonhalting proof is established.
The target is the actual blank-tape machine, not an arbitrary starting state
of its arithmetic reduction. All numerical step counts below are macro steps
unless explicitly stated otherwise.

## Research objective

The goal is an elegant structural construction explaining the actual blank
orbit: for example, a symbolic invariant, a well-founded ranking, or a
recursively defined family with proved base, closure, and terminal behavior.
Finite computation should test and falsify proposed structure; Lean should
verify the resulting mathematical argument. Increasing exhaustive searches
or numerical kernel evaluations is not the main route. The existing finite
exclusions are constraints on possible constructions, not the intended
final proof.

`WeightedForest.md` refines the tree interpretation so that the universal
main orbit follows actual selected edges and each fuel cost equals the
number of off-path children. `WeightedForest.lean` verifies that forest,
its correspondence with the main recurrence, and both reset types with
their intervening guarded zero updates. A uniform binary expansion realizes
weighted time as ordinary depth and reset fuel as a count of internal vertices. In creation labels
`L_i` along the selected binary path, an immediate return has the exact
rule `A=L_(a+1)`: the next phase uses that label as a depth. The construction
does not yet determine the branch at that new depth. A halting proof must
also establish the exit of each zero excursion it uses. A nonhalting proof
only needs closure under finite zero returns: an infinite zero excursion
already gives nonhalting.

`FuelSequence.lean` now proves the padded-path description for every fuel
index, not only supplied finite prefixes. With `J(a)=L_(a+1)`, residue zero
modulo four gives an immediate reset to `J(a)`, residue two gives a halt,
and an odd value gives the first genuine zero update. The proof connects
each case to the actual main prefix and its boundary macro transition.
This is a general structural theorem, not a way to evaluate `J` at the
enormous next fuel or a decision of the blank orbit.

`ForestGap.lean` proves a coupling across every finite nontrivial zero
excursion: its output fuel lies strictly between two consecutive selected
main gadgets. The theorem includes the actual macro run and explicit zero
guards and exit. `ForestGap.md` derives the exact selected-set rank
`rank(A)=w_(j+t+2)` when the excursion starts at fuel `w_j` and makes
`t+1` zero updates. This rank consequence is reviewed mathematics; the gap
and transition are Lean checked. It completes the comparison with immediate
returns, whose rank is `a+1`, but does not determine the branch at depth `A`.

`RationalCostCocycle.md` gives a complementary finite inverse construction
on valid rational-base addresses: four offsets recover main costs and three
offsets invert the normalized zero chain. It recognizes completed reset
ancestry, but selecting the valid path at a requested weight still requires
the integer-address constraint. Ignoring that constraint accepts nonintegers,
so finite local control alone does not decide the next phase. This note is
reviewed mathematics, not a new Lean result.

`WeightedTree.md` gives an exact weighted outcome word and a rational-tree
interpretation of its costs. `WeightedTree.lean` proves the local parent/fuel
identity, the immediate-reset boundary identity, and a closed subtree family:
the `j`th balanced main point has ancestor eight after `j` parent projections.
A width-three interval with a common ancestor is preserved at each step;
this supplies the induction. The proofs use the established main-step and
reset correspondence and only a two-step base calculation. The unresolved
construction must relate a reset's numerical node value to its new weighted
position on the fixed seed-four itinerary. The subtree family still includes
halting residues and does not supply that relation.

`RecursiveActions.md` constructs the endpoint-reset action on the full
ternary itinerary tree. Translation `T` and inverse reset `G` have finite
recursive equations, although the reset action has infinitely many
sections: on one constant input ray it already generates the full universal
main word. This is a reviewed mathematical construction, not a Lean theorem
or a proof of reset closure. It makes the same remaining distinction precise:
acting on the itinerary of the integer `A` does not locate position `A` in
the fixed seed-four weighted itinerary.

`PhaseGeometry.md` records a new closed relational invariant: a zero-phase
shadow separated by at least three from adjacent universal main points
remains between their successors, with gaps at least seven. The only aligned
zero-entry seed comes from checkpoint 2, which blank ancestry cannot reach.
The positive integer-affine cost-two embedding is unique. Thus the existing
coupling cannot splice a blank zero excursion into a known main prefix;
a successful cancellation must use additional structure. The note also
records exact reset-section restrictions and the carry obligation in a
balanced-digit representation. These are reviewed mathematical arguments,
not a global invariant excluding halting or new Lean certificates.

`PhaseCodes.md` gives the exact polynomial updates and the unresolved reset
step of a proposed ordinal construction. Contracting inverse ancestry alone
does not resolve that step: it makes the past of each fixed checkpoint
finite, while forward reset depth increases. An injective exponentially
growing map can have an infinite forward ray. A termination construction
needs a proved forward decrease and control of intervening zero excursions;
a nonhalting construction instead needs a family containing the initial
checkpoint, disjoint from the main-phase halting gaps, and closed under
every finite first return. Every main phase ends after finitely many
funded decreases, so the remaining possibility is an infinite zero
excursion, which is itself nonhalting. Neither construction has been
established.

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

An independent source audit checked the alternative
[one-counter-plus-bit acceleration](https://github.com/google-deepmind/cryptids/blob/745c4e27153c4f748f3304625e65228bec127145/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_HHH0RA.lean#L729)
in `google-deepmind/cryptids` (blob
`0a59f135cf7a9033afb898d3c7fd30389f9452b5`). Its boundary states satisfy
`L(false,b)=C(0,b)` and `L(true,b+2)=C(1,b)` in this repository's notation.
The bit distinguishes the two old fuel boundaries, and `drainA` executes
the same finite main phase in shifted coordinates. Its structural recursion
proves termination of that drain, not termination of the iterated
`highLevelNext` map. The source's final theorem is a halting equivalence,
not a decision of the blank orbit. No dependency or new Lean claim is
imported from that source.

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
instead enters the zero-counter boundary. `FuelSequence.lean` proves the
corresponding decomposition for all fuel indices and the actual boundary
transition in each case, using the padded sequence described above.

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
lake build proofs.LucysMoonlight.Audit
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
`main_probe_results.json` records six larger probes and their binary
hashes and reproduction commands. Cooperative time limits discard an
unfinished query and retain the last completed state.

The larger probes start at the zero-reset successors of **odd** arbitrary
checkpoint parents 13, 19, 21, 23, 25, and 29. Their parents cannot themselves be reset
checkpoints on the blank-tape orbit, since every reset produces an even
first counter. These computations test a broader hypothesis only.

| Parent | Supplied successor counter | Main transitions | Following zero updates | Outcome |
| --- | ---: | ---: | ---: | --- |
| 13 | 76,983,134 | 46,187,745 | 0 | Reset |
| 19 | 1,523,070 | 913,923 | 1 | Reset |
| 21 | 205,383,518 | 123,229,040 | 2 | Reset |
| 23 | 28,882,142 | 17,328,122 | 1 | Reset |
| 25 | 77,019,102 | 46,209,368 | 0 | Reset |
| 29 | 205,384,350 | 123,229,542 | 20 | Reset |

The next larger test **halts**, refuting a general zero-image protection
claim. Starting at the arbitrary odd parent `C(33,8)`, 18 main steps, two
zero updates, and a reset reach `C(3894696046,8)`. That checkpoint consumes
3,894,696,045 counter units in 2,336,814,258 main steps, leaving `a=1`
and `n % 3 = 2`. Thus `b=2*n` is one modulo three, and the next macro
transition halts. The total from `C(33,8)` is 2,336,814,280 macro steps.

`large_probe.patch` reproduces the scratch evaluator with larger caps,
250-million-step query chunks, and checkpoint import. The production
evaluator's limits remain unchanged. `large_probe_results.json` records
commands, bounded initial/resume runs, hashes, and the independently checked
final Python transition. The 413 MB endpoint is not committed.

This is an exact native computation, **not a Lean-certified run**. It
refutes protection for all zero-family outputs or all chains with a zero
excursion in their ancestry. Since parent 33 is odd, it does not refute a
claim restricted to zero excursions entered from even checkpoint parents.
It does not decide the blank-tape trajectory.

`CheckpointParity.lean` checks the relevant scope restriction: every macro
transition ending in `(a,8)` has even `a`. It follows that `C(33,8)` never
occurs in the blank arithmetic run. This concerns the selected macro
checkpoints, not every possible raw configuration inside a macro transition.
It makes no claim about reachability of the even child `C(3894696046,8)`.

A nearby even-parent follow-up reuses the completed native prefix rather
than repeating it. Parent 36 immediately resets to `3894696068`, which is
22 larger. At the shared endpoint its remaining counter is 23; 13 further
main steps consume 22 and reach the halting branch. Those steps require
only the saved endpoint modulo `3^100`, with the finite precision identity
above guaranteeing the same residues. The follow-up is recorded in
`large_probe_results.json`. Parent 36 reaches first counter zero before its
reset, but performs **no zero-loop update**, so it still does not refute the
nontrivial-even-zero-family conjecture. This is also native evidence, not
a Lean certificate of the long prefix.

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

`Counterexamples.lean` now checks the two explicit halting examples above
by kernel evaluation, without axioms. It also certifies a failure of
monotonicity within the eligible even-parent zero-reset family:

```
106 -> 140798331682995129670378273542958830
110 -> 57420441154205565143604374910
```

The first phase takes 61 main steps and 19 zero updates; the second takes
64 main steps and one zero update. Both have guarded single-phase reset
certificates, yet the smaller parent produces the larger output. Neither
parent is asserted to occur on the blank-tape orbit.

The narrower family of zero resets actually produced by the universal
main trajectory used by arbitrary checkpoints must also be restricted by
parent parity if it is to support a surviving protection conjecture: the native parent-33 example
belongs to the universal zero-entry family and halts. For eligible even
parents, small completed examples alone cannot establish closure. Testing
arbitrary states with the right congruence is not a substitute for testing
that narrower family.

## Coupling the two phases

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

## Exact obstruction to affine modular invariants

`AffineClock.lean` classifies every constant-increment affine main-phase
clock `L(a,x) = alpha*a + beta*x`, where `x=b/2+4`. For any integer modulus
`M`, the clock changes by `c` on every reachable even main step if and only if

```
M divides 5*beta
M divides alpha - 2*beta
M divides c + 4*beta.
```

Necessity already follows from four edges in the certified blank prefix.
The first three have first-counter decrement two and normalized-counter
increments 15, 40, and 105. The edge at blank macro index seven has decrement
one and increment 743. Subtracting their clock equations gives divisibility
of `25*beta` and `90*beta`; `2*90 - 7*25 = 5` gives the first condition,
and the other two follow by subtraction. Conversely, every main step obeys

```
x' - x = 5*q + 2*delta - 4,
q = floor((x+1)/3),
delta = its first-counter decrement.
```

This proves sufficiency on all even main states whose decrement fits,
without a reachability assumption. The result is a complete classification
of this specified clock family, not a bounded search. Every such clock is
an image of the existing order-five clock; it supplies no new parity bit.
In particular every affine clock modulo two is trivial. If `c=0`, then
the coefficients are zero modulo `M` for **every** modulus, so there is no
nonconstant affine modular invariant of this form even on the reachable
main steps. Constant offsets cancel and do not change this conclusion.

This excludes one way to exploit even checkpoint parents. Nonlinear
invariants, clocks with state-dependent increments, and relations involving
reset ancestry remain outside the theorem. No clock across resets is asserted.

## Recovering checkpoint ancestry

The partial first-return map from `C(a,8)` to the next `C(A,8)` has a
contracting inverse. Here a first return must be reached in finitely many
macro transitions; a phase that halts or stays forever in its zero loop
has no return. This is a statement about checkpoint parents, not arbitrary
machine-state predecessors or all earlier checkpoints on a trajectory.

For an **immediate reset**, meaning one with no zero-loop update, `A` is
divisible by four. It has a parent exactly when `2*A+3 = F^j(4)` for some
`j >= 1`. Its parent is then `w_j-1`. This includes both the zero-counter
boundary with `n % 3 = 0` and the one-counter boundary with `n % 3 = 1`.
The checked inverse of the balanced map recovers the index and weight
from the supplied endpoint.

For a reset **after one or more zero updates**, `A % 16 = 14`. The terminal
normalized zero value is `y = 3*(A+2)/16`. Its possible predecessors under
`Z(y) = floor(8*y/3)`, excluding a prior zero exit, are

```
current y % 8 = 2: predecessor = (3*y+2)/8
current y % 8 = 5: predecessor = (3*y+1)/8
otherwise: no legal predecessor
```

At each reversed point, put `N(y) = floor((3*y-1)/2)`. It is a valid
zero-entry seed precisely when `N(y) = F^j(4)` for some `j`; the checkpoint
parent is `w_j`. Every candidate on the universal orbit has `y >= 3`.
Each reverse chain contracts and is finite.

The new ingredient in `ResetInverse.lean` is an interlacing inequality:
for `y >= 3` and `k >= 0`,

```
F^k(N(y)) + 6 <= N(Z^(k+1)(y))
N(Z^(k+1)(y)) + 4 <= F^(k+1)(N(y)).
```

Thus, once a transformed zero orbit meets the universal main orbit, its
later points lie strictly between consecutive main-orbit points and cannot
meet it again. There is at most one zero-family parent. Immediate and
zero-family output residues are disjoint, so they cannot provide competing
parents either.

Lean checks the interlacing theorem, uniqueness of explicit single-phase
reset certificates, that each certificate gives an actual macro run, and
that its parent counter is strictly smaller than its output counter.
The stronger checked bound is `4 * 2^(a/2) <= A` for every
`ResetCertificate a A`. Main-orbit values grow at least as `4*2^j`,
while the cost through `j` steps is at most `2*j`; the exact reset
equations give the bound in both certificate families. This makes reverse
ancestry logarithmically contracting. It gives neither existence of a next
reset nor a bound on the number of forward resets.
The first-return classification above is a mathematical argument; its
completeness as a characterization of all return traces is not yet a Lean
theorem. The Python inverse is independently tested, not extracted from Lean.

`reset_inverse.py` implements the finite reverse search with a work budget.
An exhausted budget reports incomplete ancestry rather than no parent.
Its default predecessor domain is all natural counters; the ancestry mode
restricts to even parents, as required along a blank-tape reset chain.

```
python proofs/LucysMoonlight/reset_inverse.py 4232
python proofs/LucysMoonlight/reset_inverse.py \
  --checkpoint-file proofs/LucysMoonlight/checkpoints.json --ancestry
```

Independent comparison with `search.step` checks all possible outputs up
to one million, including outputs with no parent. It also checks small
forward phases, work limits, and the known large checkpoint ancestry.

This recovers the supplied large checkpoint's ancestry
`A <- 11292 <- 14 <- 0` using small reverse steps. It does **not** compute
the successor of `A` or prove that its phase resets. An injective, growing
partial map with a contracting inverse can have either finite or infinite
forward chains; ancestry uniqueness alone does not decide this root's chain.

The remaining question is whether the actual halt set
`{w_j+1 : F^j(4) % 3 = 2}` has a provable intersection with, or exclusion
from, that specific chain. Treating every value `14 mod 16` as a reachable
zero-family output is already refuted. Neither a residue condition nor
finite successful probes supplies the required relation.

The zero phase itself reduces to `y -> floor(8*y/3)`, exiting when `3 | y`.
The main and zero-phase maps are instances of rational-base arithmetic;
growth, density-zero exceptional sets, or probability-one heuristics do
not settle the specific reachable orbit. Relevant primary literature is
[Lagarias–Sloane, Approximate Squaring, §5](https://arxiv.org/abs/math/0309389),
[Dubickas, On integer sequences generated by linear maps](https://doi.org/10.1017/S0017089508004655),
and [Andrieu–Eliahou–Vivion, rational-base normality](https://arxiv.org/abs/2510.11723v2).
None is being invoked here as a proof that Lucy's Moonlight halts.

For related binary-splitting methods, see Elsenhans,
[Numerical verification of the Collatz conjecture for billion digit random numbers](https://doi.org/10.1007/s40993-026-00811-5),
Lemma 5.6. Its construction of a residue-class affine iterate is relevant
prior art for recursive evaluation. It does not provide a query whose cost
is logarithmic in the number of Moonlight transitions.

Completion requires an argument deciding the specific infinite orbit.
The machine bridge is now checked. The certified lower bound and the
structural identities are preparation for the missing argument, not completion.

## Obstruction to semilinear safety invariants

The next proof-method result concerns the exact two counters, rather than
one chosen modular expression. A **safety invariant** is a set `I` that
excludes every `(1,3*q+1)` and contains the live successor of each of its
members. A **semilinear** set is a finite union of sets of the form
`base + N*period_1 + ... + N*period_k`, with natural-number vector bases
and periods.

The kernel-checked theorem is that **every semilinear safety invariant for
this recurrence is empty**. The core Lean formalization is in
`SafetyCore.lean`, `RayControl.lean`, `RayTransport.lean`, and
`SemilinearSafety.lean`. The final theorem `Safety.semilinear_safe_empty`
has only the stated safety and semilinearity hypotheses; its axiom audit
contains only `propext`, `Classical.choice`, and `Quot.sound`.
`Safety.no_semilinear_blank_invariant` specializes this obstruction to
invariants containing `(0,0)`. The mathematical argument and final formal
statements were independently reviewed.

The key arithmetic fact is that a vertical progression
`{(a,b+p*t) : t>=0}`, with `p>0`, contains a halting trajectory whenever
`a >= 2*v_3(p)+1`. Its first `v_3(p)` residues can be fixed, but every
later finite residue word can be selected by restricting the progression
parameter modulo a power of three. Choose enough residue-zero main steps
to reduce the first counter to one, then select the halting residue.
Any lower-counter vertical progression in a safety invariant can instead
be restricted and advanced to a positive horizontal progression through a
reset.

Finite semilinear geometry then supplies the contradiction. A component
cannot have both a positive-first-coordinate period and a vertical period:
that would yield one of the forbidden high-counter vertical progressions.
The remaining components satisfy a common bound
`a <= A or b <= C*a+D`. However, a progression with positive periods in
both coordinates has main-phase images with period vector
`(3^k*u,8^k*v)`. Their slopes eventually violate any such bound.
Horizontal progressions give horizontal progressions at arbitrarily large
heights, which the remaining finitely many components cannot cover.
Vertical progressions reduce to the horizontal case. All nonzero periods
are therefore excluded.

Finally, a nonempty safe invariant cannot be finite. The potential
`6*a+b` is nondecreasing on every live transition, and strictly increases
when `b>0`; every live successor has positive `b`. A finite live cycle is
therefore impossible.

The classical equivalence between Presburger-definable and semilinear
sets gives a mathematical consequence: no finite Presburger safety formula
on these exact counters can contain the blank start. The equivalence is
an external theorem, not part of the Lean formalization:
Ginsburg–Spanier, *Semigroups, Presburger formulas, and languages*,
Pacific J. Math. 16(2) (1966), Theorem 1.3, p. 288
([publisher PDF](https://msp.org/pjm/1966/16-2/pjm-v16-n2-p09-p.pdf)).

There is also an external automata consequence. Restrict a regular safety
language to the fixed-block configurations `(1011)^a 1^b 10 [C] 0`.
Finite-state iteration of each fixed block is eventually periodic, so
the accepted exponent pairs form a semilinear set. For deterministic
automata with additive integer weights, the accumulated weights are affine
on each eventual residue class; fixed interval or other Presburger
acceptance conditions still give a semilinear exponent set. The checked
machine-to-macro simulation transfers raw safety to macro safety. Thus
ordinary FAR and these additive weighted FAR certificate classes cannot
prove nonhalting for this machine, regardless of automaton size. This
consequence is a mathematical argument, not a Lean formalization of the
automata or their checkers. Nonadditive weights and different, non-Presburger
encodings are outside its scope.

None of these obstructions establishes that the machine halts. If its
blank trajectory is infinite, its full reachable set is still an inductive
safety invariant; the theorem would require that set to be nonsemilinear.

## Bounded Spacer search

`spacer_search.py` encodes the exact natural-counter recurrence with seven
live Horn clauses, the selected initial fact, and the exact bad-state
clause. An optional Z3 Spacer search with `z3-solver==5.4.1.0` returned
**unknown** on the unbounded blank query. The recorded attempt used a
110-second internal deadline, a 120-second external limit, and a 2 GiB
address-space cap. It emitted an internal lemma-inductiveness assertion
diagnostic. Its retained cover even admits `(1,1)`, so it is not a safety
certificate. No inference about halting is made from these diagnostics.

`spacer_results.json` retains the exact clauses, historical outputs,
hashes, solver version, budgets, and reproduction commands. The runner
checks 72 small states and the complete concrete halting trajectories from
`(30,8)` and `(12,8)` against `search.step`; these are finite implementation
checks, not a universal proof of the Horn encoding. Tiny solver controls
confirm an immediate halt, a zero-step safe horizon, and one safe blank
step. More difficult finite fixtures can time out as well.

The dependency-free check is:

```
python proofs/LucysMoonlight/spacer_search.py --suite ground \
  --output /tmp/lucy-spacer-ground
```

Use a new or empty output directory. The optional solver and bounded full
search commands are recorded in `spacer_results.json`; they are not
required by the Lean proof. The semilinear obstruction above explains why
increasing a search for a finite Presburger safety invariant cannot produce
a valid blank-safety certificate, even if the machine is nonhalting.

## Positional ternary invariants

A separate search uses automata on the paired ternary digits of `(a,b)`,
read least significant digit first. This class can describe nonsemilinear
sets (for example, powers of three), so the obstruction above does not
exclude it. It is distinct from automata reading the unary tape blocks and
from the earlier one-input rational-base outcome experiments.

`positional_checker.py` constructs the exact step relation as seven finite
carry automata. For example, the first main case is the conjunction
`a-a'=1` and `3*b'-8*b=18`; natural output counters and reduction modulo
three enforce the branch guards. The checker exhausts finite products to
test initial inclusion, zero-padding consistency, exclusion of every
halting pair, and closure under every live transition. It returns concrete
counterexamples or an explicit resource-limit result. This is an audited
native checker, not a Lean soundness theorem, and no verified invariant is
currently available. `PositionalAutomata.md` gives the exact encoding and
the carry argument; its dedicated tests compare against the independent
macro implementation, including large ternary digit boundaries.

The first learner used integer arrays and timed out at four states.
Replacing those arrays with Boolean transition and prefix-state variables
made the same four-state class decidable in the bounded experiment. A
five-state run also returned UNSAT. These are native finite-class search
results, not a halting decision or a formal exclusion of all positional
automata. The six-state run returned UNKNOWN at the shared deadline after
52 refuted candidates; seven and eight states were not attempted. The
final 304 exact transition implications and 33 explicit halting negatives
can seed a future search without repeating the discarded candidates.
Search budgets, counterexamples, and reproduction commands are preserved
with the learner artifacts.

A six-state continuation reused those constraints, rejected 54 further
candidates, and again returned UNKNOWN within its 110/120-second limits.
It retained 351 exact edges and 40 halting negatives. The native exclusion
through five states is unchanged; seven states was not attempted. The
latest seed is `positional_results.json` trial `boolean_six_resume`.

## Other exact restrictions found during this search

`MainOrbitObstructions.md` gives mathematical proofs that the universal
main residue word is not eventually periodic and that the exact main
counters satisfy no eventual fixed-order constant-coefficient linear
recurrence, even with real or complex coefficients. It also excludes a
single scaling constant with a fixed rounding offset for the whole orbit.
The short prefix already makes the required rounding-error interval too
wide. These arguments do not prove a complexity lower bound for arbitrary
residue queries and do not exclude eventual or state-dependent decoding.

`OrdinalCandidates.md` records exact failures of the direct Goodstein
analogy, including every fixed natural fuel coefficient as a uniform rank
over all funded checkpoint phases for `B_next=ceil(8*B/3)`. The general
counterexample need not be blank-reachable; other ordinal codings and
narrower reachable invariants remain open. Both notes
are mathematical arguments, not Lean theorems or decisions of the machine.

## A certificate for halting in the next main phase

The next search aims directly at halting from the certified large checkpoint.
Its candidate predicate `J` contains `(A,8)`, excludes every `(0,b)` and
`(1,3*q+2)`, and is closed under the three main-transition relations. Halting
states are allowed. Every accepted nonhalting state then has a main successor
with smaller first counter. At first counter one, residue zero would force
forbidden counter zero and residue two is forbidden directly; residue one
halts. Strong induction proves a halt within at most `a` macro transitions
from every accepted `(a,b)`.

`MainPhaseCertificate.lean` checks this implication and its composition with
the known prefix and actual-machine bridge. Its arithmetic theorem uses only
`propext` and `Quot.sound`; the actual-machine corollary additionally uses
`Classical.choice` through the existing bridge. These are conditional
theorems: no predicate containing the large checkpoint is supplied.

`main_phase_checker.py` checks positional DFA candidates using the exact
three main-relation products and two regular forbidden languages.
`MainPhaseCertificates.md` states the contract and remaining formal
checker-to-predicate obligation. A finite-language fixture for `(30,8)`
passes; fixtures that reset or reach counter zero fail. These fixtures test
the certificate method, not the unknown large checkpoint. The new learner
uses the large checkpoint as its positive seed and permits halting states;
the earlier nonhalting learner's blank-positive and halt-negative samples
are deliberately not reused.

`MainPhaseAutomata.lean` proves the generic word-level carry identities and
finite product-invariant argument in core Lean. Table completeness is an
explicit hypothesis: sound individual edges alone cannot justify closure.
`PairedTernary.lean` supplies the natural-counter representation, padding,
word alignment, and forbidden-language arguments. Its final constructor
produces a numeric `MainPhaseCertificate` from explicitly stated local
rejecting subsets and universal main-word preservation. The concrete carry
and DFA tables, their finite proof obligations, and the actual checkpoint
membership still need to be supplied. These general lemmas do not assert
soundness of an arbitrary Python execution or provide the missing target
certificate.

The bounded actual-checkpoint trial returned native UNSAT for two and three
states. At four states it rejected 65 candidates and timed out, retaining
409 valid main edges. A second, bounded run pinned the target's accepting
endpoint by state renaming and learned a batch of nine counterexamples
from one candidate; its next solver call returned UNKNOWN. The latest
`main_phase_results.json` seed `batched_four_five` retains 418 main edges.
At that point five and six states were not attempted. These results do not establish
whether the checkpoint halts or resets. All concrete constraints and
counterexamples were independently replayed against the recurrence.

The concrete `Phase30Fixture.lean` now checks the entire carry-table,
product-invariant, padded-word, and numeric-certificate pipeline for the
known first-phase halter `(30,8)`. Its final theorem proves halting within
30 macro steps using the generic certificate, with only the standard Lean
axioms. The input JSON and generator are not trusted. This separate fixture
check takes about three minutes and 7.1 GiB; its exact command is in
`MainPhaseCertificates.md`. A corresponding certificate containing the
large checkpoint remains missing.

The next finite-class result is now kernel-checked. The large checkpoint
has low eight ternary digits equal to 3906. Any accepting tail in a DFA
with at most four states can be shortened to at most three letters, forcing
acceptance of some `(3906+6561*q,8)` with `q<27`. Every one of these 27
starts reaches a forbidden zero or reset boundary in its first main phase.
`TernaryPumping.lean` checks the pumping and representation argument;
`NumericalExclusions.lean` checks all 27 numerical witnesses through a shared
104817-update orbit, split into 131 independently checked segments. This
rules out every padded paired-ternary main-phase halting certificate with
at most four states. It does not rule out larger certificates or determine
Lucy's outcome.

The exact negative corpus now contains 8051 distinct checkpoint samples,
combining all 8025 necessary rejections through fuel 10000 with these 27
targeted values (one overlap). The learner leaves first-phase halters
unlabeled and retains only the actual giant checkpoint as a positive.
The same shortest-path argument bounds the number of accepting states by
`s-4`, so a five-state candidate has a single accepting state. That
generalized bound is independently reviewed mathematics, not yet a Lean
theorem. A bounded five-state search using it returned UNKNOWN in its first
solver call, without a candidate. Six states was not attempted; all 418
main edges remain available. Exact provenance, scope, resource bounds, and
reproduction commands are in `MainPhaseCertificates.md` and the search
artifacts.
