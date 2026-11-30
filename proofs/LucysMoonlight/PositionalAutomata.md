# Positional ternary invariant certificates

This is a new certificate class, not a discovered invariant. Its members are
regular languages over paired positional digits. Such predicates need not be
semilinear; for example, a regular positional language can recognize powers of
three. Neither existence nor nonexistence of a Lucy certificate in this class
is currently established.

## Encoding and certificate

The alphabet is `0..8`, where `3*da+db` denotes the two ternary digits `(da,db)`.
A word `s_0 ... s_(L-1)` denotes

    a = sum_i (s_i // 3) * 3^i,
    b = sum_i (s_i % 3) * 3^i.

Digits are least significant first. The empty word denotes `(0,0)`. Appending
any number of symbol-zero letters preserves the denoted pair. Arbitrary joint
zero padding is allowed; input and output of a transition need not have the
same canonical length.

A certificate is JSON with `transitions` (n lists of nine state numbers) and
`accepting` (n booleans). Its initial state is zero. We require

    accepting[q] == accepting[transitions[q][0]]

for every state, including unreachable ones. This is stronger than necessary,
but guarantees that the accepted predicate is independent of zero padding.
It does not require the zero transition to be a self-loop.

## Exact successor relation

Use four natural variables `(a,b,c,d)`, where `(c,d)` is the successor. Every
live transition belongs to exactly one of these seven relations:

| Branch | Equalities |
|---|---|
| Main residue zero | `a-c=1`, `3*d-8*b=18` |
| Main residue one | `a-c=2`, `3*d-8*b=40` |
| Main residue two | `a-c=2`, `3*d-8*b=50` |
| Zero residue one | `a=0`, `c=0`, `3*d-8*b=7` |
| Zero residue two | `a=0`, `c=0`, `3*d-8*b=-1` |
| Reset from zero | `a=0`, `3*c-2*b=0`, `d=8` |
| Reset from one | `a=1`, `3*c-2*b=8`, `d=8` |

The equations themselves impose all branch guards: natural `c` gives the
main budget, while reduction modulo three gives the required residue of `b`.
There is no auxiliary branch classifier and no division approximation.

For an equation `sum_j h_j*x_j=K`, start its carry at `C_0=-K`. On four input
digits `e_j`, require `C_i+sum_j h_j*e_j` divisible by three and set

    C_(i+1) = (C_i+sum_j h_j*e_j)/3.

Accept precisely when the final carry is zero. After L digits the invariant is

    3^L * C_L = sum_j h_j*(x_j mod 3^L) - K.

With finite words the right hand side is the entire desired equality. Carry
states are finite: `|C_i| <= max(|K|, sum_j |h_j|)` is preserved because each
digit is at most two. The constructed branch machines have 21, 33, 37, 10,
10, 8 and 9 reachable states. Trimming states without any accepting suffix
preserves their accepted relations. The checker computes this trimming with
reverse reachability, rather than assuming any bound on witness length.

## Verification

1. Check certificate shape and padding invariance, and require state zero
   accepting (the arithmetic blank is `(0,0)`).
2. Check intersection with the exact halting language. Its words start with
   symbol `(1,1)` and continue with arbitrary symbols `(0,db)`.
3. For each live branch, exhaust the product of its carry machine with two
   copies of the candidate DFA. A reachable relation-accepting state with
   input accepted and output rejected is a closure counterexample.

The checker returns a concrete numeric witness for every initial, halting or
closure failure. A padding failure returns its two DFA states; it may involve
an unreachable state and therefore need not have a numeric witness. Optional
product-state resource limits return `ok: null`, never verification.

When all finite products are exhausted without a counterexample, the accepted
predicate contains blank, avoids the halting branch and is closed under the
exact recurrence. Induction would then prove nonhalting. This implication is
presently a mathematical checker argument; there is no Lean checker theorem
and no accepted certificate yet. A future Lean certificate could provide the
finite reachable product-state sets, check initial membership and closure,
and check the absence of rejecting final products.

## Bounded synthesis protocol

For n states, synthesize all nine transition destinations and the acceptance
bits, require initial acceptance and padding equivalence, and impose ICE
constraints on finite examples. Reachable configurations are positive;
halting configurations are negative; exact step pairs give implications.
Use the exact product checker to obtain new counterexamples. A closure
counterexample adds `Accept(a,b) -> Accept(c,d)`; a halt counterexample adds
`not Accept(a,b)`. Repeat until verified, UNSAT, or an explicit resource cap.

UNSAT for valid samples excludes only the searched n-state class; a timeout
excludes nothing. A finite numeric pass is never a certificate. The independent
native checker is `proofs/LucysMoonlight/positional_checker.py`; it has no solver
dependency. The bounded learner and its result artifacts are separate.

From the repository root:

```sh
python proofs/LucysMoonlight/positional_checker.py --stats
python proofs/LucysMoonlight/positional_checker.py path/to/certificate.json
python -m unittest discover -s proofs/LucysMoonlight -p test_positional_checker.py -v
```

The certificate path in the second command is a user-supplied candidate;
there is currently no verified Lucy certificate included in the repository.
`positional_checker_audit.json` records the native validation scope, not a
nonhalting certificate or a Lean soundness theorem.

The optional bounded learner is `positional_synth.py`, using
`z3-solver==5.4.1.0`. Its recorded trials and validated implication seeds live
in `positional_results.json`. One bounded run, with separate cooperative and
external time limits, is:

```sh
python proofs/LucysMoonlight/positional_synth.py --states 4 --encoding boolean --seconds 110 --external-seconds 120 --seed-implications proofs/LucysMoonlight/positional_results.json --seed-trial array_four --output /tmp/lucy-positional-four
```

`--seed-trial array_four` selects thirteen previously discovered exact
transition implications; `three_state_ice` selects twelve. Seeds are finite
constraints, not presumed accepting invariants. An optional `--solver-path`
can select an isolated installation of the pinned solver. These synthesis
results and solver UNSAT reports are native evidence, not Lean certificates.

The recorded native result excludes candidates with at most five states.
Six states returned UNKNOWN at the shared deadline; seven and eight were
not attempted. No candidate passed the exact checker. The first record
retained 304 live transition implications and 33 explicit halting negatives.
A subsequent six-state continuation rejected 54 further candidates and
again returned UNKNOWN. Its `boolean_six_resume` trial now retains 351 live
edges and 40 halting negatives. A bounded continuation can reuse them with:

```sh
python proofs/LucysMoonlight/positional_synth.py --states 6 --encoding boolean \
  --seconds 110 --external-seconds 120 \
  --seed-implications proofs/LucysMoonlight/positional_results.json \
  --seed-trial boolean_six_resume --output /tmp/lucy-positional-six-next
```

This continuation command is supplied for future work; it is not an
additional completed search. The seed reader rechecks every live edge
and halting negative before adding it. Without Z3, replay the concrete
recorded facts with:

```sh
python proofs/LucysMoonlight/positional_synth.py \
  --check-results proofs/LucysMoonlight/positional_results.json
```

This route differs from raw-tape FAR, whose exponent-pair invariant would be
semilinear, and from one-input rational-base automata queried for checkpoint
outcomes. It allows a nonsemilinear relation between both positional counters.
