# Recursive actions on the itinerary tree

This is a mathematical proof, not a Lean theorem. It does not decide the
blank-tape orbit. It concerns the affine map used by an **immediate
endpoint reset**, not the entire checkpoint first-return map `P`, and not
the operation of looking up position `A` in the fixed weighted outcome word.

## 1. The ternary itinerary tree

Extend the main map to the 3-adic integers by

\[
F(z)=\frac{8z+c_r}{3},\qquad r=z\bmod3\in\{0,1,2\},
\qquad(c_0,c_1,c_2)=(9,25,20).
\]

The numerator is divisible by three on its prescribed residue class. In
particular this definition applies to half-integers, since two is a unit
in the 3-adic integers. Reduction of a half-integer modulo three means
multiplication by the inverse of two modulo three.

Each branch is a bijection from its residue class onto the 3-adic integers.
Its inverse is

\[
B_r(y)=\frac{3y-c_r}{8}.
\]

The itinerary map is

\[
Q(z)=(z\bmod3,F(z)\bmod3,F^2(z)\bmod3,\ldots).
\]

Every length-`k` itinerary is exactly one residue class modulo `3^k`:
compose the inverse branches, whose slope is `3^k/8^k`. Nested residue
classes give a unique 3-adic integer. Consequently `Q` is a homeomorphism
from the 3-adic integers to the full ternary sequence space. More precisely,
the common-prefix length of `Q(z)` and `Q(z')` is `v_3(z-z')`.

## 2. The immediate endpoint reset has an exact recursive tree action

At an immediate-reset boundary, let `n'` be the next **unrestricted** main
point. It is an auxiliary endpoint, not the actual post-reset half-counter,
which is four. The new checkpoint fuel is

\[
A=h(n'),\qquad h(z)=\frac{z-3}{2}.
\]

For actual integer endpoints, `n'` is congruent to three modulo eight, and
`A` is a nonnegative multiple of four. Here we extend `h` to all 3-adic
integers. It preserves all 3-adic distances, so

\[
\widehat h=Q\circ h\circ Q^{-1}
\]

is an automorphism of the rooted ternary itinerary tree.

There is an explicit formula for every section of this automorphism. Let

\[
g_v(z)=z/2+v,\qquad v\in\mathbb Z_3.
\]

At input residue `r`, let `r'` be the residue of `r/2+v` modulo three. The
section, expressed again in numeric coordinates, is

\[
F\circ g_v\circ B_r=g_{v'},\qquad
v'=\frac{8v-c_r/2+c_{r'}}{3}.
\]

The displayed numerator is divisible by three in the 3-adic sense because
`r'` was selected as the output residue. Starting with `v=-3/2`, every
translation remains a half-integer. Thus this formula is an exact recursive
construction of the reset action; it does not posit a finite state set.

## 3. The action is not finite-state

The 3-adic integer `-4` has constant itinerary `222...`, since

\[
F(-4)=\frac{-32+20}{3}=-4.
\]

On the other hand,

\[
h(-4)=-7/2,\qquad -7/2\equiv1\pmod3,
\qquad F(-7/2)=\frac{-28+25}{3}=-1,
\]

and

\[
-1\equiv2\pmod3,\qquad F(-1)=\frac{-8+20}{3}=4.
\]

Therefore

\[
\widehat h(222\ldots)=12\,Q(4).
\]

The main residue word `Q(4)` is not eventually periodic. For completeness,
if a period of length `p>0` began at index `N`, repeated branch composition
would give

\[
3^p m_{j+1}=8^p m_j+D,
\qquad m_j=F^{N+jp}(4),
\]

for one integer `D`. The positive integer differences
`Delta_j=m_{j+1}-m_j` would satisfy

\[
3^{pj}\Delta_j=8^{pj}\Delta_0.
\]

Hence `3^{pj}` would divide the fixed positive integer `Delta_0` for every
`j`, which is impossible. Positivity follows from `F(n)>n` for positive
integers. This is the same argument as `MainOrbitObstructions.md`, Section 1.

A finite Mealy transducer maps an eventually periodic infinite input to an
eventually periodic output: after the input enters its period, its state
paired with the input phase takes only finitely many values. Applying this
to the constant input `222...` contradicts the displayed output. Therefore
**no finite Mealy transducer realizes the full endpoint-reset tree action**.

There is also a direct section proof. After the input prefix `2^k`, write
the section as `g_{v_k}`. Since `B_2(-4)=-4`,

\[
v_k=F^k(h(-4))+2.
\]

For `k>=2` this is

\[
v_k=F^{k-2}(4)+2.
\]

These translations are strictly increasing and distinct. Distinct affine
maps give distinct conjugate tree sections, so the automorphism has
infinitely many sections. This also identifies the obstruction precisely:
one constant input ray already generates the entire unknown main orbit.

The synchronous finite-state exclusion still applies if a proposed machine
is required to work only on **all arithmetically admissible immediate-reset endpoints**
`n'=8q+3`. Those numbers form a dense subset of the 3-adic integers: for
any modulus `3^k`, multiplication by eight is invertible, so a nonnegative
`q` realizes every residue class. Both tree maps are continuous, and
agreement on this dense subset would force agreement everywhere. This
argument does not apply to a machine required only on the particular
blank-reachable endpoints; that subset has not been shown dense.

## 4. The variable-cost coding does not make this action finite-state

Use the complete binary prefix code

\[
0\mapsto1,\qquad1\mapsto00,\qquad2\mapsto01.
\]

Its word lengths are the main costs `(1,2,2)`. Infinite decoding is
unambiguous. An eventually periodic binary stream decoded by this finite
prefix parser gives an eventually periodic ternary stream: pair the parser
state with the input period phase and observe that a codeword is emitted
at least every two bits.

Thus the encoded `Q(4)` is not eventually periodic. The endpoint-reset
action sends the periodic encoded input `(01)^infinity` to

\[
00\,01\,\operatorname{code}(Q(4)),
\]

which is not eventually periodic. It follows that no **total deterministic
finite-state stream transducer with finite output words per input symbol and an infinite
output on every infinite input** realizes this action in the binary cost
coding. The total/infinite-output condition matters: a transducer permitted
to stop emitting on the constant ray would not be covered by this argument.

The same nonperiodicity conclusion holds for the outcome encoding
`0->Z, 1->ZR, 2->ZH`: split at each `Z` to recover the residue sequence.

This statement concerns processing the entire coded endpoint itinerary.
It does not rule out a specialized finite certificate for the blank orbit,
a finite grammar with unbounded symbolic parameters, a stack transducer,
or a recursive construction whose set of sections is infinite.

## 5. Finite recursive equations for translation and reset

To make the last distinction concrete, let `T` be numeric translation by
one conjugated into itinerary coordinates. Its root permutation is
`0->1->2->0`, and its three sections are respectively

\[
T^8,\quad T,\quad T^{-1}.
\]

Indeed their numeric translations are

\[
\frac{8-c_0+c_1}{3}=8,\quad
\frac{8-c_1+c_2}{3}=1,\quad
\frac{8-c_2+c_0}{3}=-1.
\]

In particular `T^3` has the identity root permutation and all three sections
equal to `T^8`. There is a short recursive description despite infinitely
many distinct sections.

The inverse endpoint-reset map `G(n)=2n+3` also has a finite recursive
description. Its root permutation exchanges one and two, and its three
sections are

\[
T^2G,\qquad T^{-5}G,\qquad G.
\]

Composition is right to left. In numeric coordinates these sections are
`2n+5`, `2n-2`, and `2n+3`, obtained from
`F(G(B_r(n)))`. The exact relation `GT=T^2G` follows from
`G(n+1)=G(n)+2`; the endpoint-reset action is `G^{-1}`. Thus finite
recursive equations do describe both seed translation and endpoint resets.
They do not require a finite set of sections.

Equivalently, the reset action itself has root permutation `(12)` and
sections `(H T^{-2}, H, H T^5)`, where `H=G^{-1}`.

Also

\[
Q(n)=T^{n+4}(222\ldots)
\]

for integer `n>=-4`, and an immediate reset endpoint `n'=2A+3` gives
`Q(n')=T^{2A+7}(222...)`.

These are exact constructions but do not identify the outcome at weighted
position `A` in `Q(4)`. The root action concerns the itinerary of the numeric
seed `A` or `2A+3`; checkpoint execution instead uses `A` as a **depth in the
fixed seed-4 weighted word**. No rank/select identity connecting these two
uses of `A` has been established here. In particular none of these formulas
proves that the second reset image avoids the halting-fuel set, or proves
that the blank orbit halts.
