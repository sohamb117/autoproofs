# Geometry of the zero/main coupling

These are independently reviewed mathematical proofs, not new Lean theorems.
They use exact identities and inequalities, without a numerical orbit search.
Neither halting nor nonhalting of the blank machine follows from this note.

Let

- `n_j = F^j(4)`, where `F(3q)=8q+3`, `F(3q+1)=8q+11`,
  `F(3q+2)=8q+12`;
- `w_j` be the cumulative cost (one on residue zero, two otherwise);
- `Z(y)=floor(8y/3)`;
- `N(y)=floor((3y-1)/2)` and `H(y)=5y-6`.

A zero excursion entered from a checkpoint has parent fuel `a=w_j`,
`n_j%3 != 0`, and seed `y=floor(2*n_j/3)+1`, so `N(y)=n_j`.
The first actual zero update produces second counter `8*y-3`.
If `y_t=Z^t(y)`, the guarded excursion has `3∤y_i` for `i<t` and
`3|y_t` at its reset. The output checkpoint is

`A=16*y_t/3-2`.

Here `t` counts normalized updates **after** construction of the seed; the
actual number of zero updates is `t+1`.

## 1. A closed gap family

The main map has two elementary properties:

1. `F(u+3)=F(u)+8`.
2. If `u<=v`, then `F(u)<=F(v)+1`.

Consequently

`u+3 <= v  ==>  F(u)+7 <= F(v)`.

A point initially separated by at least three from two consecutive
universal-main points stays strictly between their respective successors.
This is a genuine invariant of the coupled three-point dynamics, with the
separation increasing from at least three to at least seven after one step.

## 2. Exact classification of coupling alignment

Away from a zero exit, the existing exact coupling is

`F(H(y))=H(Z(y))`.

At the zero seed, direct calculation gives

```
F(N(y)) = 4*y+7    if y is odd,
F(N(y)) = 4*y+4    if y is even.
```

Thus `H(y)-F(N(y))` is `y-13` or `y-10`, respectively.
The universal sequence starts `4,19,59,...`.

- For `j=0`, `y=3`, and `H(y)=9` lies between `n_0=4` and `n_1=19`,
  with gaps five and ten.
- For `j=1`, `y=13`, and `H(y)=59=n_2`. This is the unique aligned
  universal zero-entry seed.
- For every `j>=2`, `n_j>=59`, hence `y>=40`. Therefore
  `F(n_j)+3 <= H(y)`. Also `F(z)>=2*z+3`, so
  `F^2(n_j)-H(y) >= 3*y+17 > 3`.
  Thus `H(y)` lies strictly between `n_{j+1}` and `n_{j+2}`, with
  both gaps at least three.

Applying the gap invariant and the guarded coupling gives:

```
j=0:  n_t < H(y_t) < n_(t+1),
j>=2: n_(j+t+1) < H(y_t) < n_(j+t+2).
```

The exceptional `j=1` instead gives `H(y_t)=n_(t+2)` throughout its guarded
zero excursion. It requires checkpoint fuel `w_1=2`.

The blank reset ancestry never contains checkpoint 2: its first positive
checkpoint is 14, and every subsequent completed reset strictly increases
the checkpoint fuel. Hence **no blank zero excursion can splice its exact
cost-two shadow into the universal main orbit**. The zero/main coupling is
exact, but its seed is in a permanently separated gap.

This differs from the existing `N(y)` interlacing result: here the coordinate
is the actual cost-two conjugacy `H(y)`, and the exceptional alignment is
classified explicitly.

At the exit, the reset formula also gives the exact identity

`5*A = 2*F(H(y_t)) + 16 = 2*F^(t+1)(H(y)) + 16`.

It does not remove the separation or identify the next phase's stopping
index. That stopping index is still selected by the new fuel `A`.

## 3. Uniqueness of the affine cost-two coupling

For the balanced main coordinate `R(x)=F(x-4)+4`, suppose a positive
integer-slope affine map `h(y)=a*y+b` has both properties for every sufficiently
large `y` not divisible by three:

- `R(h(y))=h(Z(y))`;
- the corresponding main step has cost two.

On a cost-two branch, `3*R(x)=8*x+k`, with `k` either zero or five.
For `y=1 mod3`, `3*Z(y)=8*y-2`; for `y=2 mod3`, it is `8*y-1`.
Writing the two corrections as `k_1,k_2` therefore gives

`5*b+k_1=-2*a`, and `5*b+k_2=-a`.

Their difference forces `k_1-k_2=-a`. Positivity leaves only
`k_1=0,k_2=5,a=5,b=-2`.

So the existing balanced embedding `h(y)=5*y-2` is the unique positive
integer-affine cost-two embedding of this kind. The actual parent coordinate
`N(y)+4`, of slope `3/2`, cannot replace it. Nor can a fixed relative number
of main and zero iterations align these affine leading terms: that would
require `(8/3)^m=10/3` for an integer `m`, impossible by prime factors.
This is a restriction on uniform affine identities, not on nonlinear or
ancestry-dependent constructions.

## 4. A small reset-section invariant

Every universal `n_j` is 3 or 4 modulo eight, including `n_0=4`.
For immediate resets this implies

`A mod32 ∈ {4,8,16,28}`.

For zero-entry seeds it implies

`y mod16 ∈ {3,8,13,14}`.

If the zero exit occurs at normalized time `t=0`, these seed classes and
`A+2=16*y/3` give `v2(A+2)∈{4,5,7}`. If `t>=1`, the previous zero input was
not divisible by three, so `y_t mod8` is two or five. Then only valuations
five or four are possible. In particular every zero-reset output is 14 or
30 modulo 32.

Every positive blank checkpoint therefore lies in

`{4,8,14,16,28,30} mod32`.

This restriction alone is not a safety invariant: the known arbitrary-root
halter 4232 is in class eight. It records a genuine property of the reset
section without asserting that every number in those classes is reachable.

## Limits of the cancellation approach

A fixed word of `k` main/zero updates followed by a reset has slope
`2*8^k/3^(k+1)` in its incoming second counter (the additive term depends on
the word). This is greater than one for `k>=1`; the zero-update-free case
`k=0` has slope two thirds. Counting normalized zero updates requires adding
the initial seed-construction update.

Across two fixed reset words the affine state matrix can lose all input
dependence, since each reset fixes the second counter at eight. This does
not establish a finite closed family: the discarded numerical value becomes
the next first counter and thereby determines the next word's unknown
length and boundary guards. Treating that length as fixed would assume the
very stopping event still requiring proof.

The results above identify the precise seed mismatch and an invariant
separating the shadow orbit. They supply no descending rank or closed safe
family for the full blank ancestry.

## Balanced digits and the carry obligation

The coordinate `z=10*y-3` gives another exact description of a guarded zero
update. Write `z=3*q+d` with balanced digit `d` equal to minus one or one.
Then `z'=8*q+d`. Since `8=3^2-1`, a finite balanced ternary word
`z=sum d_i*3^i` has the following coefficients before carry normalization:

```
c_0 = d_0-d_1,
c_1 = -d_2,
c_i = d_(i-1)-d_(i+1)   (i>=2).
```

Carry normalization is essential. For any coefficient `c=d+3*k`, with
`d` in `{-1,0,1}`, replace `c` by `d` and add `k` to the next position.
This general rule also handles coefficients of magnitude three created by
earlier carries. Each carry changes the formal polynomial by a multiple of
`t-3`, so it preserves evaluation at three, not the polynomial itself.

Ignoring carries already fails at `y=1,z=7`. Its digits `[1,-1,1]` produce
raw coefficients `[2,-1,-1,1]`. Applying the stencil again without
normalizing predicts a constant coefficient divisible by three. The actual
normalized word is `[-1,0,-1,1]`, representing 17, whose next image is 47,
not divisible by three. This is a small counterexample to the shortcut,
not a claim about a blank-reachable zero seed.

Moreover, an additive digit statistic `sum d_i*w_i` unchanged by every
carry must satisfy `w_(i+1)=3*w_i`. It is therefore a scalar multiple of the
numeric value. A positive multiple increases under the guarded zero map;
it cannot be a descending rank. Nonlinear or history-dependent codings are
not excluded by this argument.

There is a more informative invariant before carries. Write the raw update as
`A(P)=(t-t^(-1))*(P-d_0)+d_0`. For the golden ratio `phi`, satisfying
`phi^2=phi+1`, one has `phi-phi^(-1)=1`; hence `A(P)(phi)=P(phi)`.
Normalization changes this by `(phi-3)*C(phi)`, so the invariant does not
survive arbitrary carries. The valid zero steps with `z=17,47,127,337` have
normalized polynomial values

```
phi-1,  phi-1,  -phi,  10*phi+7.
```

The last step increases this value and its absolute algebraic norm (from
one to nineteen), so neither is a universal zero-phase descent measure.
These states are not claimed to be blank-reachable; an ancestry-specific
use of this coordinate is not excluded. For this ring-valued statistic,
imposing all formal carry identifications gives the universal quotient
`Z[phi]/(phi-3) = Z/5Z`, since `3^2-3-1=5`. This recovers the existing
modulo-five class and explains its appearance in the affine coupling. It
does not classify arbitrary nonlinear carry-aware invariants or supply a
new rank.

## Relation to approximate multiplication

Putting `x=(8/3)*y` turns the zero recurrence into
`x'=(8/3)*floor(x)`, and `x` is integral exactly when `3` divides `y`.
Equivalently, `Z` belongs to the residue-affine class `P_(8/3)` studied by
Lagarias and Sloane, with corrections `0,-2,-1` in its three residue classes.
Their [Approximate Squaring, arXiv version 2](https://arxiv.org/pdf/math/0309389),
Section 5, Theorem 7, bounds the exceptional set; Conjecture 4 concerns its
finiteness. Those results do not supply termination of Lucy's particular
zero excursions. This identifies relevant literature, not a reduction that
settles the machine or an assertion about the current status of every
special case.
