# An exact weighted forest and its binary expansion

**Partial structural construction.** The main orbit is a selected path in
a fixed forest, and its fuel costs count off-path children. A binary
expansion realizes weighted time as ordinary depth and immediate-reset fuel
as a count of internal vertices. The relation between that count and the
next selected depth remains unresolved; no outcome for Lucy is asserted.

`WeightedForest.lean` verifies the arithmetic conjugacy, the forest
partition, the cost identity, the universal path, and both kinds of reset
transition, including the guarded zero updates. The binary expansion and
the interpretations of finite forest sizes below are independently reviewed
mathematical arguments, not additional Lean theorems.

## 1. Compress the two octal classes

Every universal half-counter lies in `{8q+3,8q+4:q>=0}`. Use

```
phi(8q+3)=2q,       phi(8q+4)=2q+1,
decode(m)=8*floor(m/2)+3+(m%2).
```

Residues modulo three are unchanged. In compressed labels the universal
path starts at `m_0=1`, with

```
m_(j+1)=f(m_j),
f(6q+s)=16q+(2,4,9,8,14,15)_s,     0<=s<6.
```

`decode_step` proves `F(decode(m))=decode(f(m))`; `universal_decode`
identifies this path with the existing universal main orbit. Its cost is
one when `m%3=0`, and two otherwise.

## 2. The exact forest

There are two roots, numbered zero and one. Assign child blocks in the
following order within each group of six parents. Every displayed child
offset has an additional `16q`.

| Parent | Child offsets | Arity | Selected child |
| --- | --- | --- | --- |
| `6q` | `2,3` | 2 | first |
| `6q+1` | `4,5,6` | 3 | first |
| `6q+3` | `7,8` | 2 | last |
| `6q+2` | `9,10,11` | 3 | first |
| `6q+4` | `12,13,14` | 3 | last |
| `6q+5` | `15,16,17` | 3 | first |

The blocks partition every label at least two exactly once. Every child
`c` of `p` satisfies `c>=2p+1` and `c>p`, so no cycles are possible and
repeated parent lookup reaches one of the two roots. The selected child is
exactly `f(p)`. These facts are established by `unique_parent`,
`roots_have_no_parent`, `child_ge_twice_parent`, and `selected_child`.

For an explicit inverse, write `c-2=16q+e`, `0<=e<16`. The parent is
`6q` for `e=0..1`, `6q+1` for `2..4`, `6q+3` for `5..6`, `6q+2` for
`7..9`, `6q+4` for `10..12`, and `6q+5` for `13..15`.

At each selected step, the number of other children is arity minus one,
which is exactly the main cost. Expand just the selected path from root
one, leaving its siblings and the other root unexpanded. After `j`
expansions the frontier therefore has `2+w_j` leaves. The equality between
the sum of off-path children and the existing `phaseWeight j` is proved by
`offPath_eq_phaseWeight`.

## 3. A uniform binary expansion

Replace every original node `O_p` by a two-internal-vertex binary gadget.
Its zero child is a helper `J_p`; its one child is a leaf slot. The helper
has leaf slots `00` and `01`. Thus the slots are `(1,00,01)`.

For `r=p%3`, put the selected original child in slot

```
beta(0)=1,     beta(1)=00,     beta(2)=01.
```

When `r=0`, put the sole other original child in slot `00` and a dummy
terminal leaf in `01`. Otherwise put the two other original children, in
increasing numeric order, into the unused slots in the displayed slot order.
Every original node and helper is internal with two children; only the
dummies are terminal. The two roots are `O_0` and `O_1`.

This specifies one fixed binary forest. Its selected infinite path from
`O_1` has word `beta(r_0) beta(r_1) ...`; after `j` original steps its
depth is exactly `w_j`. At a code boundary, fuel exhaustion gives `Z`.
After the first zero of a two-bit code, the selected continuation is zero
for `R` and one for `H`. The selected path never enters a dummy.

Ordinary order-preserving binarization would also reproduce the costs,
but would use one internal vertex for a two-child parent and two for a
three-child parent. The uniform padding is what makes the next count exact.

## 4. What an immediate reset counts

Expand the gadgets for every original label `p<M`, including their helpers,
and leave the exposed unexpanded original nodes as frontier leaves. Since original
parents have smaller labels, this is an ancestrally closed finite binary
forest. It has exactly `2M` internal vertices and `2M+2` frontier leaves.

At either immediate-reset boundary, let `m_j` be the auxiliary next main
label. Its half-counter is `decode(m_j)=2A+3`, so the reset fuel is

```
A=2*m_j.
```

`immediate_reset_label` proves the actual macro transition to `(A,8)`;
the auxiliary endpoint is not the actual next half-counter, which is four.
Thus `A` is exactly the number of internal vertices in the binary prefix
forest with original labels below `m_j`, or its frontier size minus two.

The same reset has a separate contour interpretation in the unexpanded
original forest. The labels below `M` form an ancestry-closed finite forest;
adding a stem above each included root gives exactly `M` edges, hence
contour length `2M`. This does not assert that contours of successive
numeric prefixes are prefixes of one infinite tour.

## 5. The zero excursion starts just before the selected child

The same compressed coordinates identify the non-immediate case precisely.
At a zero-counter boundary with `m%3!=0`, the first actual zero update
produces a second counter `8y-3`, where

```
y=f(m)-1.
```

Put `D(y)=ceil(8y/3)-1`. For positive `y`, the remaining normalized zero
phase is

```
3 does not divide y:  y -> D(y),
3 divides y:         reset to fuel A=2*D(y).
```

`zero_entry_label`, `zero_update_label`, and `zero_exit_label` prove these
actual macro transitions. The final `D` in the second line forms the auxiliary
reset label; it is not an additional zero update of the tape. This description does not
assert that a divisible `y` is ever reached.

In the rational tree with parent `pi(c)=floor(3c/8)`, the label `D(y)` is
the last child of `y-1`. That tree differs from the reordered weighted
forest above. Thus this is an exact link between two specified forests,
not a claim that the zero excursion follows the selected main path.

## 6. A precise count-to-depth problem

Give `O_m` creation label `2m` and `J_m` creation label `2m+1`. Let `L_i`
be the label at depth `i` on the selected binary path. Then

```
L_(w_j)=2*m_j,
L_(w_j+1)=2*m_j+1     when the next cost is two.
```

The labels strictly increase. At fuel `a`, an even `L_a` means `Z`, a label
congruent to three modulo six means `R`, and one congruent to five means
`H`. A label congruent to one modulo six never lies on this path. Within
the `Z` case, a label divisible by six resets immediately; the other two
even classes enter a genuine zero excursion.

For either immediate-reset case, the auxiliary next main point occurs at
binary depth `a+1`. Consequently the exact return rule is

```
A=L_(a+1).
```

`FuelSequence.lean` formalizes this path without building a finite prefix
certificate. Write `g` for the padded successor and `f` for the compressed
main successor:

```
g(2m)   = 2f(m)       if 3 divides m,
g(2m)   = 2m+1        otherwise,
g(2m+1) = 2f(m),
L_0=2,  L_(a+1)=g(L_a).
```

The total definition also assigns values to unused helpers; the inductive
`label_decomposition` theorem proves that none occurs on this path.
Put `J(a)=L_(a+1)`. The next label packages the boundary classification:

| Next label | Actual boundary transition from fuel `a` |
| --- | --- |
| `J(a) mod 4 = 0` | Immediate reset to `C(J(a),8)` |
| `J(a) mod 4 = 2` | Halt |
| `J(a)` odd | First zero update to `C(0,4J(a+1)-11)` |

For the odd case, the normalized zero seed is `J(a+1)/2-1`; the zero
excursion's eventual return remains a separate question. In the halting
case `J(a)` is an auxiliary label, not a counter produced by the machine.
The Lean theorem `phase_boundary` proves an actual run after `j+1` macro
steps, where `j` comes from the original/helper decomposition at fuel `a`.
It does not confuse this macro count with the fuel index `a+1`.

The construction therefore identifies the missing interface explicitly:
the old return produces a **creation label**, which the next phase uses
as a **depth** on the same selected path. The forest equations do not yet
determine the branch at that new depth. A count of internal vertices alone
does not determine which child of a helper the selected path takes there.

In particular the creation labels are not heap addresses. The first three
original path nodes are `1,4,14`, both transitions having binary depth two.
If node four's heap address were `2*4=8`, any depth-two descendant would
have address `32..35`; node fourteen instead requires `2*14=28`.

Nor does the literal original-forest contour encoding give hydra descent.
If a positive even fuel `a` is represented by the original prefix with
`a/2` nodes, that prefix has height at most `floor(log_2(a/2))`. At an
immediate reset the endpoint index satisfies `w_j=a+1`, hence
`j>=a/2+1`. The new prefix below `m_j` contains the selected path through
depth `j-1`, so its height is at least `a/2`. This rules out a
height-nonincreasing prune-and-copy interpretation of this particular
encoding; it does not exclude other hereditary representations.

Neither a reset-stable family excluding `H` nor a well-founded rewrite
whose exhaustion implies `H` has been obtained. A nonhalting family must
contain the initial checkpoint and be closed under every finite first
return; it need not prove zero termination, since an infinite zero
excursion is already nonhalting. A halting construction must additionally
prove that every zero excursion it encounters exits. These remain
obligations for a proof of the blank machine's outcome.

`ForestGap.md` strengthens the zero-return description: every completed
nontrivial zero excursion produces an unselected creation label in a
specified gap, with an exact selected-set rank. `ForestGap.lean` proves
the gap and the conditional actual transition. The new rank still has to
be related to the branch at the new depth.
