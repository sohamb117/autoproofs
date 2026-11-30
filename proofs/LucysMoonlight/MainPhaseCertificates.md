# Single-phase halting certificates

This is a certificate specification and an implemented native checker. No
certificate for the large checkpoint has been found or assumed.

Use the same paired, least-significant-first ternary encoding as the repository
`positional_checker.py`, including the empty `(0,0)` word and arbitrary joint
zero padding. Let J be the numeric predicate accepted by a candidate DFA.

For a supplied natural checkpoint `(A,8)`, check:

1. J accepts `(A,8)`.
2. No `(0,b)` is in J.
3. No `(1,3q+2)` is in J.
4. Every successor under each of the three exact main branches is in J when
   its predecessor is in J. These are the first three relation machines of
   the existing checker, and contain all natural solutions of

       a-c=1, 3d-8b=18;
       a-c=2, 3d-8b=40;
       a-c=2, 3d-8b=50.

The halting language is allowed, not forbidden. DFA state zero need not be
accepting; in fact it must reject because its empty word represents `(0,0)`.
The prior nonhalting learner's blank-positive samples are not applicable.

## Why the certificate proves halting

Strong induction on a proves that every accepted `(a,b)` halts within a macro
steps. Counter zero is excluded. At a=1, residue two is excluded directly;
residue zero would force an accepted successor with a=0, contradicting (2).
The only remaining residue is one, which halts in one step. At a>=2 the exact
main step is live and decreases a by one or two. Its successor is accepted by
(4), so induction applies. The extra halting transition is included in the
bound n<=a.

[`MainPhaseCertificate.lean`](MainPhaseCertificate.lean) checks this conditional
rank argument in core Lean as `main_phase_certificate_halts`. Its theorem
`blank_halts_of_main_phase_certificate` combines a certificate containing the
known large checkpoint with the checked 6822-step prefix. The theorem
`actualMachine_halts_of_main_phase_certificate` then uses the existing checked
machine bridge to conclude halting of the actual six-state machine.

These are conditional theorems. The file does not formalize the Python DFA
checker or supply an accepted predicate for the large checkpoint. A future
native certificate must supply concrete carry and DFA tables, prove their
finite local conditions, and prove membership of the large checkpoint.
No target certificate has been found.

## Exact finite checking

Padding acceptance is checked as before on every DFA state. The zero-counter
bad language consists of arbitrary words over `(0,db)`, including the empty
word. The reset bad language begins with `(1,2)` and continues over `(0,db)`.
Finite graph reachability checks both intersections. Closure uses only the
three exact main-relation products. Product exhaustion is universal over all
natural states, not a finite numeric test. Resource caps return unknown.

If a small certificate exists, these checks bypass the actual A main steps:
their state spaces are bounded by the fixed relation-machine sizes times the
square of the certificate size, plus O(log A) seed evaluation. There is no
claim that a small certificate must exist. If this checkpoint instead resets
or enters zero phase, no certificate in this class exists for it.

## Fixtures and target integrity

`finite_set_dfa` exactly recognizes a finite set of numeric pairs and all its
zero-padded representations. It provides test certificates, not extrapolation.
The known first-phase halter `(30,8)` reaches `(1,115528696)` after 16 main
updates and halts on the next macro transition. Its finite trace produces a
128-state DFA, accepted by the checker. Targets 12 and 14 instead reach reset
boundaries `(1,6344)` and `(1,16934)` after 6 and 7 main updates, respectively;
their finite-trace DFAs are rejected. Target 2 reaches zero at `(0,38)`.

The large target is read directly from the last entry of the existing
`checkpoints.json`. Its decimal SHA-256 is checked, and only the source path,
macro index, digit count and digest are recorded in the fixture metadata.
Preserved synthesis histories retain the exact positive seed for replay. No
next-phase outcome is assumed or fabricated.

[`MainPhaseAutomata.lean`](MainPhaseAutomata.lean) checks the generic carry-table
and product-invariant argument at the word level, including completeness of
the listed arithmetic transitions. [`PairedTernary.lean`](PairedTernary.lean)
proves representation of every natural pair, preservation under zero padding,
alignment of input/output words, and rejection of both forbidden numerical
boundaries from finite closed rejecting subsets. Its
`numeric_main_phase_certificate` theorem constructs the numeric certificate
when these hypotheses and universal main-word preservation are supplied.
`main_relation_iff` verifies that the three natural linear-equation branches
are exactly the funded main rules. Each candidate needs concrete table
instantiations and their finite checks. These modules do not certify the
native checker implementation or assert a target certificate.

`Phase30Fixture.lean` now supplies a complete concrete instantiation for
`(30,8)`. It checks the 128-state DFA, padding, both rejecting subsets, all
three carry tables including their completeness on every tuple digit, and
the three reachable-product closure witnesses. It then constructs
`MainPhaseCertificate (Numeric delta accept 0)` and proves a halt within
30 macro transitions through the generic certificate theorem. This validates
the whole formal pipeline on a known example; it supplies no certificate for
Lucy's large checkpoint.

The source tables and generator are untrusted inputs: Lean checks every
semantic obligation with `decide +kernel`. The final theorem uses only
`propext`, `Classical.choice`, and `Quot.sound`. Independent review checked
regeneration, all table edges and completeness, all product witnesses, and
membership. Reproduce this deliberately separate, heavier fixture check:

```sh
python proofs/LucysMoonlight/generate_phase30_fixture.py \
  proofs/LucysMoonlight/phase30_tables.json /tmp/Phase30Fixture.lean
cmp proofs/LucysMoonlight/Phase30Fixture.lean /tmp/Phase30Fixture.lean
lake env lean -s 65536 -j 1 /tmp/Phase30Fixture.lean
```

The tested build took 174.6 seconds and 7.1 GiB peak resident memory. The
balanced lookup representation has not been tested with Lean's default
thread-stack setting. The fixture is kept out of the default root imports;
its final declarations print their own axiom audit.

The native checker and tests are `main_phase_checker.py` and
`test_main_phase_checker.py`; `main_phase_fixtures.json` records the small
fixture outcomes and the large target's identity, not a certificate for that
target. From the repository root:

```sh
python -m unittest discover -s proofs/LucysMoonlight -p test_main_phase_checker.py -v
python proofs/LucysMoonlight/main_phase_checker.py path/to/candidate.json --checkpoint-file proofs/LucysMoonlight/checkpoints.json
```

The second command requires a user-supplied DFA candidate in the positional
checker format. Supplying `--target 30` selects the small known first-phase
halter instead. Native verification is separate from the conditional Lean
theorem; neither the fixture tests nor the mathematical contract supplies the
currently missing large-checkpoint certificate.

## Recorded bounded searches

The actual-checkpoint search returned native UNSAT for two and three states,
then rejected 65 four-state candidates before returning UNKNOWN. A batched
four-state continuation added nine counterexamples from one more candidate
and also returned UNKNOWN. A later five-state run, strengthened by the
negative corpus and pumping bound below, returned UNKNOWN without producing
a candidate. Six states was not attempted. No candidate passed. These native
solver judgments are not Lean certificates or a decision of the checkpoint's
outcome; the separate kernel-checked four-state exclusion is described below.

`main_phase_results.json` preserves the exact histories, source snapshots,
target identity, budgets, and independently replayed constraints. Its latest
`batched_four_five` seed contains 418 exact main edges. The learner imports
only validated main edges, never the earlier nonhalting search's positive
or negative samples. The compact digit trie avoids quadratic storage for
the 6,083-digit target word. Optional counterexample batching still requires
all branch products to exhaust before reporting verification; a cap alone
can never verify a candidate.

Replay the concrete records without Z3:

```sh
python proofs/LucysMoonlight/main_phase_synth.py \
  --check-results proofs/LucysMoonlight/main_phase_results.json
```

With the optional pinned `z3-solver==5.4.1.0`, a future bounded continuation
can reuse all retained constraints:

```sh
python proofs/LucysMoonlight/main_phase_synth.py --first-state 5 --last-state 6 \
  --batch-per-branch 32 --target-state-one \
  --pumping-accepting-bound \
  --negative-corpus proofs/LucysMoonlight/main_phase_negative_samples.json \
  --seconds 110 --external-seconds 120 \
  --seed-edges proofs/LucysMoonlight/main_phase_results.json \
  --seed-trial batched_four_five --output /tmp/lucy-main-phase-next
```

The completed five-state run used these constraints. Exact corpus regeneration
took 3.87 seconds, constraint construction about 31.91 seconds, and the single
solver call 74.49 seconds. It returned UNKNOWN within the shared 110-second
internal budget (110.80 seconds externally), with no kill or diagnostic error.
The 418 edges are unchanged. Repeating the command is a new attempt, not a
stronger result. Construction and solving share the internal deadline; the
parent enforces the external deadline and workers have a 2 GiB address-space
limit.

## Exact negative checkpoints and the four-state obstruction

Let `n_j = halfRun j 4` and `w_j = phaseWeight j`. Every main-phase certificate
must reject `(w_j,8)`: its funded main prefix reaches first counter zero.
It must also reject `(w_j+1,8)` when `n_j % 3 = 1`, because that prefix reaches
the reset boundary `(1,2*n_j)`. `MainPhaseNegatives.lean` proves both generic
exclusions. The residue-two gaps halt in the first phase, but are not required
positive examples for a candidate.

`main_phase_negatives.py` regenerates and independently replays the full
bounded prefix with `search.step`. Through fuel 10000, there are 8025 necessary
negative checkpoints (6025 zero boundaries and 2000 reset boundaries); 1976
fuels remain unlabeled. The corpus also includes the targeted 27 checkpoints
`3906 + 6561*q`, for `0 <= q < 27`. One overlaps the base range, so the union
contains 8051 distinct negatives. The huge checkpoint remains the sole
positive. No rejected checkpoint is asserted to be globally nonhalting.

These 27 values exclude every certificate with at most four states. The
actual large checkpoint satisfies `A % 3^8 = 3906`. After its first eight
paired digits, the remaining second-counter digits are all zero. In a DFA
with at most four states, any accepting tail can be shortened to at most
three letters by deleting loops. The shortened word therefore represents
one of those 27 checkpoints, contradicting the necessary rejection.
`TernaryPumping.lean` proves the shortening and numeric representation argument,
including arbitrary zero padding and the actual checkpoint's low digits.

`JointOrbit.lean` connects an efficient paired iterator to `halfRun` and
`phaseWeight`. `NumericalExclusions.lean` and its 33 generated chunk modules
check the shared 104817-update orbit in 131 segments, then prove all 27
rejections for every main-phase certificate. The numerical theorem uses only
`propext` and `Quot.sound`. The complete numerical build took 114.8 seconds
and about 1.71 GiB peak sampled process-tree memory. Endpoint numerals and
Python generators are untrusted; all segment equalities and boundary
conditions use `decide +kernel`.

`FourStateExclusion.lean` joins the numerical and pumping theorems without
additional hypotheses. Its `checkpoint_excluded` and `no_certificate`
theorems rule out the stated class at the actual large checkpoint; their
only axioms are `propext`, `Classical.choice`, and `Quot.sound`.
`NumericalExclusionsAudit.md` and `numerical_exclusions_build.json` preserve
the independent reviews, per-module hashes, timings, and endpoint conventions.

The same shortest-path argument shows that any larger candidate must have
at least four rejecting states. Thus a five-state candidate has exactly one
accepting state, and a six-state candidate has at most two. This latter
generalization is an independently reviewed mathematical argument used by
the native learner; it is not currently a Lean theorem. The learner enables
it only after verifying the target prefix and every required negative sample.

Reproduce the bounded corpus and the separate numerical kernel check:

```sh
python proofs/LucysMoonlight/main_phase_negatives.py \
  --verify proofs/LucysMoonlight/main_phase_negative_samples.json
python proofs/LucysMoonlight/generate_numerical_exclusions.py \
  proofs/LucysMoonlight/numerical_exclusions.json /tmp/lucy-numerical-generated
python proofs/LucysMoonlight/build_numerical_exclusions.py \
  --seconds 600 --memory-gib 8
lake env lean -s 65536 -j 1 proofs/LucysMoonlight/FourStateExclusion.lean
```

The build retains successful chunks and records its progress under `.lake/build`.
The heavier numerical modules are separate from the default root imports.
These exclusions eliminate a bounded certificate class, not either possible
outcome of Lucy's actual blank-tape run.
