# A finite inverse-cost cocycle on valid rational-base addresses

This independently reviewed mathematical construction is not yet a Lean
theorem. It is a finite, exact backward description. It does not yet select the
main-phase outcome at a supplied fuel, and it does not decide the blank run.
The distinction between a digit word and a valid integer address is essential.

## Coordinates

Write `x=n+4`, where the universal half-counter starts at `n=4`. Its balanced
map is

    R(3q)   = 8q,
    R(3q+1) = 8q-1,
    R(3q+2) = 8q+7.

The main cost is one in the middle branch and two otherwise. The universal
balanced orbit is `x_j=R^j(8)`; its accumulated cost is `w_j`.
All its points lie in `S={x>=8 : x mod 8 is 0 or 7}`.

Put `pi(z)=floor(3z/8)`. A canonical rational-base-8/3 address of a nonnegative
integer z is read least significant digit first:

    d(z)=3z-8*pi(z),       0<=d(z)<8,
    z -> pi(z).

Iteration ends at zero. The address of 8 is `[0,1,3]`. Appending zero digits
does not change the represented value. The proved width-three invariant is

    pi^j(x_j)=8,
    pi^j(x_j-3)=8          (j>=2).

The selected orbit is not an ordinary parent-child path: a cost-one step
satisfies `pi(R(x))=x-2`, while a cost-two step satisfies `pi(R(x))=x`.

## The exact inverse on the image

Suppose y is an output and p=pi(y).

* If `y mod 8=0`, the only possible predecessor is p, with cost two.
* If `y mod 8=7`, the candidates are p, with cost two, and p+2, with cost one.

Requiring the predecessor to lie in S chooses at most one candidate, because
two numbers differing by two cannot both have residues in `{0,7}` modulo 8.
Some outputs have no such predecessor. Thus this is a partial inverse, not an
unconditional inverse on all integers.

## Four offset states

While reading the canonical address of an endpoint, let z be its current
canonical ancestor and let x be the current inverse-orbit value. Keep

    x=z+e,                e in {0,1,2,3}.

Initially e=0. Let d be the current digit of z and dPlus the next digit.
Define

    s=(3d+e) mod 8,
    c=floor((d+3e)/8).

The identities `z mod 8=3d mod 8` and

    pi(z+e)=pi(z)+c

show that s is exactly `x mod 8`. Also `pi(z) mod 8=3*dPlus mod 8`.
Choose a flag eta by the following local rule:

* if s=0, eta must be 0;
* if s=7, eta may be 0 or 1;
* otherwise reject;
* require `(3*dPlus+c+2*eta) mod 8` to belong to `{0,7}`.

There is at most one choice. Set

    eNext=c+2*eta,         recoveredCost=2-eta.

This reconstructs the exact predecessor `pi(x)+2*eta`. The offset remains
in `{0,1,2,3}`: normally c<=1; the only way c=2 is e=3,d=7, which makes
s=0 and forces eta=0. Hence four offset states and one digit of lookahead
suffice. Stopping is allowed only at the terminal address of 8 with e=0.
The fixed terminal suffix can be checked with finite extra control.

For a **valid canonical integer address**, acceptance is equivalent to
membership in `{x_j:j>=0}`. Every local transition is an actual inverse step;
reading back from the accepted terminal 8 therefore reconstructs the universal
orbit. Conversely that orbit follows the transitions above, and the
width-three invariant gives the terminal ancestor 8 with offset zero.
The sum of the output costs is exactly w_j.

For example, `x_5=1191`. Its first five address digits are `5,2,5,2,5`.
The inverse offsets are `0 -> 2 -> 1 -> 1 -> 0 -> 0`, and the recovered
costs are `1,2,2,2,2`, whose sum is `w_5=9`.

## Direct-reset ancestry

For a direct reset with output fuel A, the next universal balanced endpoint
is `X=2A+7`. If the inverse-cost recognizer accepts X with total W, its parent
checkpoint fuel is `W-1`. There are two boundary cases. A cost-one auxiliary
update corresponds to a zero-fuel boundary with `n mod 3=0`; a cost-two
auxiliary update corresponds to a one-fuel boundary with `n mod 3=1`.
Both are direct resets, and in either case the auxiliary total weight is
parent fuel plus one. Conversely an accepted X with `A mod 4=0` has one of
these two direct-reset interpretations. The remaining main residue
`n mod 3=2` would give `X mod 8=0`, so it cannot occur here.

The affine transformation `A -> 2A+7` itself has a finite carry description in
these addresses. If d is the current digit of A and c the current carry,
starting at c=7, the output digit and next carry are

    dOut=(2d+3c) mod 8,
    cNext=floor((2d+3c)/8).

The carry stays between zero and seven. After the input ends, zero input digits
flush the remaining carry. Thus direct-reset inverse ancestry is an exact
finite weighted digit relation **relative to valid integer addresses**.
For example A=4232 gives X=8471, recovered weight 13, and parent fuel 12.

## Zero-reset ancestry

A reset following at least one zero update has output `A mod 16=14`. Its
terminal normalized zero coordinate is

    yTerminal=3*(A+2)/16,

which is a positive multiple of three. The normalized zero map is
`Z(y)=floor(8y/3)`, with updates allowed only while `y mod 3` is nonzero.
Its exact partial inverse is particularly simple:

    y mod 8 in {2,5},      yPrevious=pi(y)+1.

Both residue classes give `yPrevious mod 3 != 0`, so this inverse checks the
zero guard as well as the arithmetic update.

Relative to the canonical address, maintain `y=z+e` with e initially zero.
For current digit d, put `c=floor((d+3e)/8)`. An inverse zero update is legal
exactly when `(3d+e) mod 8` belongs to `{2,5}`, and its new offset is `c+1`.
The offset stays in `{0,1,2}`; after the first update it is one or two.
These inverse zero edges have weight zero.

At a chosen inverse-zero point y, the only possible universal main seed is

    n=floor((3y-1)/2),     X=n+4=floor((3y+7)/2).

Apply the main inverse-cost recognizer to X. If it accepts with weight W,
the checkpoint parent fuel is W. The main phase has used all of that fuel,
and the next zero update produces the normalized seed y. Membership in the
universal orbit ensures y>=3 and supplies the required nonzero entry residue.
The interlacing theorem in `ResetInverse.lean` proves that at most one choice
of inverse-zero stopping point can pass this universal-orbit test.

All the remaining coordinate conversions are finite rational-base carry
relations. For clarity, their exact integer equations can be used instead
of an implicit division algorithm:

* For `A mod 16=14`, the first address digit is 2. If q=pi(A), then
  `yTerminal=(q+1)/2`. Thus read that first digit and use `2y=q+1`.
* At a stopping point with `y=z+e`, write `2X=3z+C`, where
  `C=3e+7-r` and `r=(z+e+1) mod 2`. The parity of z is the parity of its
  current address digit, so C is chosen by finite local information.

For a relation `2X=pz+C`, reading input digit d and output digit h updates
the carry by

    CNext=(p*d+3*C-2*h)/8,

requiring an integer quotient. For the first conversion p=1 and initial
C=1, the interval `-2<=C<=1` is invariant. For the second p=3 and initial
`0<=C<=13`, the interval `-2<=C<=13` is invariant. A common padded endpoint
with zero carry checks the exact equality. For valid integer input, a finite
output word has a denominator dividing a power of three, while `2X=pz+C`
makes its denominator divide two. It is therefore an integer and hence a
valid address; these conversions do not introduce half-integer outputs.
Thus the coordinate conversions,
zero inversion, and main inverse-cost cocycle compose to a finite weighted
relation on valid input addresses. The switch point can be guessed by the
finite relation; interlacing makes any accepting switch unique.

For example A=14 gives yTerminal=3. Taking no inverse zero updates gives
`X=floor((3*3+7)/2)=8`, whose weight is zero, recovering parent fuel zero.

The two reset output classes are disjoint: direct resets have A divisible
by four, while zero resets have A congruent to fourteen modulo sixteen.
Consequently this is an exact inverse-code description of **completed first
resets from checkpoints**, with direct-parent weight `W-1` and zero-parent
weight W. It makes no assertion that a given main/zero phase completes.

## Why this is not yet weighted selection

The finite control alone accepts invalid rational representations. The raw
word `[0,0,1,3]` passes one offset-zero, cost-two inverse transition and then
the terminal `[0,1,3]`. Its represented value is `64/3`, not an integer.
The actual successor of 8 is 23, whose valid address is `[5,0,1,3]`.

For a finite word d_0,...,d_(L-1), its rational value is

    sum_i d_i * 8^i / 3^(i+1).

Being an integer is an additional global condition. When the full word is
an integer z, the remaining suffix value is `(3z-d_0)/8`. Its denominator
also divides a power of three, so coprimality makes that value an integer;
the digit bound then identifies it with `pi(z)`. Induction makes every suffix
the canonical integer ancestor. Arbitrary raw words lack this property.
Counting all accepted raw paths therefore does not count the universal orbit.

The exact remaining obligation is a construction which, for a requested
weight a, selects the accepted path whose rational value is an integer and
whose cumulative cost straddles a. The known orbit guarantees a unique valid
path at each main-step depth, but neither this uniqueness nor finite local
control supplies a fast weighted selector. The direct-reset action changes
integer value to a new requested weight, so it meets precisely this unresolved
interface.

This cocycle is compatible with the infinite-state itinerary actions T/G/H:
it uses canonical rational-base integer addresses, rather than full itinerary
streams. It does not make H a finite-state action on the full ternary shift.
