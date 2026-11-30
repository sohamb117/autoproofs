# Exact phase code and the unresolved reset descent

These independently reviewed mathematical identities do not construct a global
well-founded ranking and have not been formalized in a new Lean module. The identities below give
a precise place where a successful cancellation argument would have to act.

Put `t=8/3` and `V=15*b+54`. At a checkpoint `(a,8)`, `V=174`. Keep a formal
polynomial P with `P(8/3)=V` rather than repeatedly expanding its integer value.
The exact live updates are:

| Transition | Formal update |
|---|---|
| Main residue0, cost1 | `P' = t*P` |
| Main residue1, cost2 | `P' = t*P+110` |
| Main residue2, cost2 | `P' = t*P+160` |
| Zero residue1 | `P' = t*P-55` |
| Zero residue2 | `P' = t*P-95` |

For a main word of length j, P has leading term `174*t^j` and the remaining
coefficients are the corresponding 0/110/160 corrections. The funded main
quantity `Q=t^a*P` is unchanged at cost1. At cost2 its leading degree drops by
one. A secondary fuel tie-break handles the cost1 case. This accounts exactly
for main evolution; it does not rank zero updates or resets.

At a zero reset (`a=0,b%3=0`), the output fuel A satisfies

    45*A = 2*P(8/3)-108.

At the other reset (`a=1,b%3=2`), it satisfies

    45*A = 2*P(8/3)+12.

The next checkpoint restarts P at174 and has Q=`174*t^A`. The exponent A is
the evaluated value of the preceding phase code, not its formal degree.
Already at direct main-phase resets, the new exponent is larger than the
preceding main code's degree, so this ordinal interpretation increases.
Zero updates additionally introduce negative coefficients, for which
ordinary Cantor-normal-form ordinal substitution is not defined.
For example, the first zero update from checkpoint `(0,8)` gives
`P=174*t-95`, with value 369 and reset output `A=14`. The next checkpoint
would have code `174*t^14`; the formal degree has increased from one to
fourteen on this actual blank prefix.

The negative corrections could suggest a carry/borrow interpretation. Such an
argument must specify the symbolic rewrite and its well-founded interpretation.
Equality after evaluating `t=8/3` is insufficient: the relation `3*t=8` does not
survive substitution `t=omega`. If it is used as an oriented rewrite instead,
its effect on the proposed ordinal must be proved, including every carry.

The canonical inverse-ancestry code also does not descend. A reset appends a
new phase constructor around the previous ancestry tree, so the earlier code
is a proper subtree of the next one. Any interpretation monotone under that
embedding increases. An ordinal label decremented by fiat at each reset merely
assumes that the reachable reset chain has a finite remaining length.

A grouped termination argument must establish all four obligations:

1. The blank configuration has a legal code with a specified ordinal value.
2. Every intervening main/zero excursion reaches either halt or another reset;
   a rank only on reset edges does not rule out an infinite zero excursion.
3. The actual reset produces a legal child code of strictly smaller ordinal.
4. Exhausting the code is possible only at the machine's actual halting branch.

Unique inverse ancestry, exponential reset growth, and the proved zero/main
coupling do not currently establish obligations2–4. No cancellation identity
that does establish them has been found in this attempt.
