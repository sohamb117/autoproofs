# Bounded Goodstein / hydra ranking check

No ordinal ranking proving termination was found. The following are exact
failures of the most direct interpretations, not evidence of nontermination.

## Actual base change versus the balanced main update

Write the normalized main counter x>=4 as x=3q+r. Its update is

    R(3q)=8q,
    R(3q+1)=8q-1,
    R(3q+2)=8q+7.

For q<3, changing the base of the numeral from 3 to 8 instead gives
8q+r. Thus the three branches differ from genuine base change by
0, -2, +5 respectively. The problematic last branch is the first actual
universal step: x=8=(22)_3 goes to 23=(27)_8. Replacing numeral bases by
omega changes the ordinal from omega*2+2 to omega*2+7, an increase.
Hereditary interpretation does not change this example because its
exponents are only 0 and 1.

The arithmetic is not a conversion algorithm that removes a ternary
digit from one register and appends it to an independent octal accumulator.
It multiplies the quotient itself by 8 and feeds that value back into the
same register; the next division acts on 8q plus its correction.

## Adding the decreasing fuel repairs one step but not the next

Let H_B(n) replace base B by omega in an ordinary/hereditary numeral, and
try rho_B(a,x)=H_B(x)+3a, with a proposed base schedule
B_next=ceil(8B/3). Consider the certified blank-orbit checkpoint14 prefix:

    (a,x,B)=(14,8,3) ->(12,23,8) ->(10,63,22).

Both main transitions consume two fuel units. All numerals have degree1,
so no ambiguity about hereditary exponents occurs. The ranks are

    omega*2+44 -> omega*2+43 -> omega*2+49.

The first step decreases, but the second increases.

In fact **every fixed natural-number fuel coefficient K fails as a uniform
rank over all funded checkpoint phases for this base schedule**, not merely
K=3. Let x_j=R^j(8), B_0=3,
B_(j+1)=ceil(8*B_j/3), and d_j=x_j-2*B_j. Direct calculation gives

    (B_2,x_2,d_2)=(22,63,19).

For the exact main map and this base schedule,

    8x-11 <= 3R(x) <= 8x+5,
    8B <= 3B_next <= 8B+2.

Therefore 3d_next>=8d-15, so d_next>=2d whenever d>=8. Also, if x<3B,
then x<=3B-1, hence 3R(x)<=24B-3 and R(x)<=8B-1<3B_next.
Induction from j=2 proves

    2B_j <= x_j < 3B_j,
    d_j >= 19*2^(j-2).

Because B_j>=3, these numbers have exactly the degree-one numeral
x_j=2B_j+d_j, and H_(B_j)(x_j)=omega*2+d_j. At a main step with cost
delta in{1,2}, the finite part of H_(B_j)(x_j)+K*a changes by

    d_(j+1)-d_j-K*delta >= d_j-2K.

Choose j with d_j>2K and an initial checkpoint fuel at least 2j+3, so
this main prefix is funded. The proposed ordinal rank increases strictly.
This refutes the fixed-K family as a uniform ranking on those phases.
The arbitrarily large chosen initial fuel is not asserted to be a
blank-reachable checkpoint. Unlike the K=3 example at checkpoint 14, this
general argument does not exclude a fixed-K expression restricted to some
narrower proved blank-reachable invariant. It also does not classify other
history-dependent choices of bases or ordinal notations.

## The zero phase is an independent obstacle

After normalization the zero phase is Z(y)=floor(8y/3), exiting when 3|y.
For y=5, the genuine base3-to8 change is(12)_3 ->(12)_8=10, whereas the
actual zero update is 5->13=(15)_8. Its ordinal value increases from
omega+2 to omega+5. The usual Goodstein decrement is absent here too.

Any fixed-base hereditary-numeral interpretation is increasing in its
natural-number input. Since Z(y)>y for every positive y, such an
interpretation cannot rank even one zero update downward. A global
termination proof would require a different, nonmonotone ordinal coding
or a history parameter with a verified descent rule. No termination
theorem for every positive zero start is supplied by the current work.

## Scope

These failures do not exclude an ordinal proof. A successful per-step
ranking must accommodate the +5 branch relative to base conversion,
zero updates, and resets within the same descent argument. A different
proof could rank grouped transitions or checkpoint returns while proving
termination of the intervening excursions separately. Numerical growth
and the strictly increasing potential alone do not exclude either approach;
the examples above identify particular failed identities.
