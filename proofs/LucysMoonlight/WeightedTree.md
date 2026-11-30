# Weighted itinerary and rational-tree construction

**Status: partial structural analysis, not a halting or nonhalting proof.**
The main-phase outcome word, its residue cylinders, and a rational-tree
interpretation are exact. The unresolved step is a relation between a
reset's numerical output and the next weighted position on the fixed
blank-orbit itinerary. No exhaustive search is used below.

## 1. The weighted outcome word

Write `n_j = F^j(4)`, with `F` as in `Structure.lean`, and let `w_j` be
the accumulated main-phase cost. Replace each residue `n_j % 3` by

```
0 -> Z
1 -> ZR
2 -> ZH
```

The resulting infinite word is indexed from zero by starting fuel `a`.
Its symbol at `a` describes the first main-phase boundary of `C(a,8)`:

- `Z`: the first counter reaches zero;
- `R`: the first counter reaches one with a direct reset available;
- `H`: the first counter reaches one with a halting transition available.

In particular `Z` does not assert that a zero-loop update occurs or that
a subsequent zero excursion terminates. A zero-counter boundary can itself
reset immediately. This word classifies the first main phase only.

The construction follows directly from the costs. Each `n_j` starts a
block at `w_j`. A cost-one block contains only that zero-counter boundary.
A cost-two block additionally contains the boundary at `w_j+1`, where
the residue distinguishes a reset from a halt.

## 2. Exact residue cylinders

For any finite residue word `u` of length `k`, there is exactly one
`c_u` in `[0,3^k)` whose first `k` main residues are `u`. Its full set of
nonnegative seeds is

```
n = c_u + 3^k*t,    t >= 0.
```

To prove uniqueness and existence, extend a prefix by one digit. The
three lifts `c_u + 3^k*d`, `d=0,1,2`, have endpoint values differing by
`8^k*d`. Since `8^k` is invertible modulo three, they give all three next
residues, once each. The same induction gives

```
F^k(c_u + 3^k*t) = F^k(c_u) + 8^k*t.
```

Consequently two distinct seeds have exactly `v_3(n-m)` common initial
residue symbols. This statement concerns the full three-symbol itinerary;
merging residues one and two into the same cost can produce longer cost
matches.

If `W(u)` is the total cost of `u` and `e_u=F^k(c_u)`, the funded main
phase transports the entire family

```
(a+W(u), 2*(c_u+3^k*t)) -> (a, 2*(e_u+8^k*t)).
```

Here `a,t>=0`, and the arrow consists of exactly those `k` funded main
updates. This is a mixed-base action on families, not a shortcut for
selecting the word encountered by a particular enormous fuel.

For example, if a universal orbit point satisfies `n_j=4+3^L*t`, its next
`L` residues copy the initial `L` residues, and

```
w_(j+L)-w_j = w_L,
n_(j+L) = n_L+8^L*t.
```

A further copy needs a further congruence. The immediate-reset identity
`n_(j+1)=2*A+3` gives a copy length `v_3(2*A-1)` at that endpoint. The
actual checkpoint `A=11292` has copy length zero. Reset ancestry therefore
does not by itself supply even the first symbol of such a copy.

## 3. A tree whose local child counts give the weights

Use the balanced coordinate `x=n+4`, its update `R`, and the contracting
parent map

```
pi(m) = floor(3*m/8).
```

Consider positive nodes and the distinguished set
`S={m>0 : m%8 is 0 or 7}`. Every noninitial point of a main orbit lies in
`S`; the initial point `x=8` does as well. Direct calculation gives:

| Parent residue | Distinguished children | Selected node `R(x)` | Cost |
| --- | --- | --- | --- |
| `x%3=0` | First child only | That child of `x` | 2 |
| `x%3=1` | None | Last child of `x-2` | 1 |
| `x%3=2` | Last child only | That child of `x` | 2 |

Thus the cost is one plus the number of distinguished children of `x`.
The corresponding weighted blocks are `ZH`, `Z`, and `ZR`. These blocks
are sampled along the particular orbit `x_j`; they are not concatenated
over all integer parents in breadth-first order.

In particular, for `x>=4`,

```
pi(R(x)) = x-2     if x%3=1,
pi(R(x)) = x       otherwise.
```

If the current fuel `a` pays cost `c`, both cases become one identity:

```
pi(R(x)) + 2*(a-c) + 4 = x + 2*a.
```

This is a fuel-adjusted **parent identity**, not descent of the forward
quantity `x+2*a`. In the actual first main step from `C(14,8)`, the pair
`(a,x)` changes from `(14,8)` to `(12,23)`, so that quantity increases
from 36 to 47. Applying `pi` to the new active node gives the stated
identity instead: `pi(23)+24+4=36`.

At either immediate-reset boundary, define the auxiliary node `X=R(x)`.
The reset theorem gives

```
X = 2*A+7,
8+2*A = X+1.
```

The actual next balanced coordinate is eight, not `X`. The reset converts
the auxiliary node value into new fuel. These local identities are proved
in `WeightedTree.lean`; the global traversal and reset-closure properties
are not.

## 4. A closed subtree family for the main counter

There is a positive invariant despite the cost-one lateral moves. Let
`x_j=F^j(4)+4`. Then

```
pi^j(x_j)=8.
```

In other words, the `j`th main point lies at depth `j` in the subtree rooted
at eight. This is a statement about layers, not an assertion that each
point's parent is the preceding point.

The proof uses a small interval of descendants, rather than an explicit
formula for the ends of an entire layer. For `j>=2`, preserve the stronger
property

```
x_j>=4,
pi^j(x_j-3)=pi^j(x_j)=8.
```

Since `pi` and its iterates are monotone, every point of `[x_j-3,x_j]`
then has the same ancestor eight. Directly from the three residue cases,
for every `x>=4` we have

```
x-3 <= pi(R(x)-3) <= pi(R(x)) <= x,
R(x)>=4.
```

Both projected endpoints lie in the old interval. Applying `pi^j` to
them proves the stronger property at `j+1`. The base is `x_2=63`, since
`pi^2(60)=pi^2(63)=8`. The initial cases `x_0=8` and `x_1=23` give the
unbuffered conclusion directly. This is an inductive family that contains
the whole main orbit. `WeightedTree.lean` proves the generic propagation as
`propagate_ancestor_buffer` and the orbit theorem as `universal_subtree`.

The ordinary tree depth of `x_j` from zero is therefore exactly `j+3`,
since the ancestors of eight are three, one, and zero. It controls ordinary
depth; the fuel uses weighted depth `w_j`, and neither this subtree nor its
buffer excludes the halting residue. Already `x_2=63` has that residue;
the fuel decides whether execution halts there or continues.

## 5. What a completed construction still needs

The weighted itinerary tree accounts exactly for every finite main phase.
It does not identify the outcome symbol at the fuel produced by a reset.
The natural parent relation contracts the active node, while the actual
forward update descends to a larger child and the reset starts again with
a much larger fuel.

A successful construction must bridge these two indexings: the numerical
node used to define the new fuel and the weighted position selected by
that fuel on the orbit from `n=4`. For nonhalting, a sufficient result would
be a proved reset-stable family containing the blank checkpoints and
avoiding `H`. For halting, a well-founded construction must decrease
across completed resets and also settle the intervening zero excursions.
Neither obligation follows from the local tree equations above.

`RecursiveActions.md` supplies a finite system of recursive equations for
translation and the immediate endpoint-reset action on the itinerary tree.
Its distinction between a finite recursive description and finitely many
sections is essential. It also leaves this numerical-value/weighted-position
bridge unresolved.
