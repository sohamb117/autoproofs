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
are exactly the funded main rules. Concrete table instantiations and their
finite checks remain to be supplied for any candidate. These modules do not
certify the native checker implementation or assert a target certificate.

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
and also returned UNKNOWN; five and six states were not attempted. No
candidate passed. These native solver judgments are not Lean certificates
or a decision of the checkpoint's outcome.

`main_phase_results.json` preserves both exact histories, source snapshots,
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
python proofs/LucysMoonlight/main_phase_synth.py --first-state 4 --last-state 5 \
  --batch-per-branch 32 --target-state-one \
  --seconds 110 --external-seconds 120 \
  --seed-edges proofs/LucysMoonlight/main_phase_results.json \
  --seed-trial batched_four_five --output /tmp/lucy-main-phase-next
```

This continuation command is not an additional completed run. Construction
and solving share the internal deadline; the parent enforces the external
deadline and workers have a 2 GiB address-space limit.
