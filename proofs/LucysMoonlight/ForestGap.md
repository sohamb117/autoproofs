# Exact selected-set rank of a nontrivial zero reset

The gap bounds and their actual finite-reset transition are proved in
`ForestGap.lean`. The selected-set rank consequence is an independently
reviewed mathematical argument using the binary construction in
`WeightedForest.md`; that counting argument is not yet formalized in Lean.
This extends the immediate-reset identity `rank(P(a))=a+1` to nontrivial
zero excursions, but does not determine the outcome at the new fuel.

## Definitions and indexing

Let `n_j=F^j(4)`, `m_j=phi(n_j)`, and `m_(j+1)=f(m_j)`, where

\[
f(6q+s)=16q+(2,4,9,8,14,15)_s.
\]

Let `w_j` be the cumulative main cost, with increments one when `3|m_j`
and two otherwise. In the padded binary forest the selected creation-label
sequence is strictly increasing. Its original-node labels are

\[
L_{w_j}=2m_j.
\]

If the main cost at `m_j` is two, the only further selected label before
the next original node is the helper

\[
L_{w_j+1}=2m_j+1.
\]

Define the rank function

\[
\operatorname{rank}(K)=\#\{i:L_i<K\}.
\]

Suppose a checkpoint with fuel `a=w_j` reaches its zero boundary at `n_j`,
with `3` not dividing `n_j`; this excludes the immediate zero reset.
After the first zero update, write the second counter as `b=8y_0-3`.
Then

\[
y_0=\left\lfloor\frac{2n_j}{3}\right\rfloor+1
   =f(m_j)-1.
\]

The equality follows directly from the four nonzero-residue cases of the
compression. Subsequent zero updates use

\[
Z(y)=\left\lfloor\frac{8y}{3}\right\rfloor.
\]

Write `y_t=Z^t(y_0)`. Assume `t` is the first index with `3|y_t`. Thus the
actual phase has made `t+1` zero updates before its final reset transition.
The reset fuel `A` satisfies

\[
A=16(y_t/3)-2,
\qquad A/2=Z(y_t)-1.
\]

The theorem below is conditional on this finite exit. It does not prove
termination of an arbitrary zero excursion.

## Two elementary gap bounds

For `m>=1`, direct reduction modulo six gives

\[
Z(m+3)-f(m)=(6,6,4,8,4,6)_{m\bmod6},
\]

and

\[
f(m)-Z(m-1)=(5,4,7,3,6,5)_{m\bmod6}.
\]

In particular,

\[
Z(m+3)\ge f(m)+4,\qquad Z(m-1)\le f(m)-3.
\]

Also `f(m)-m>=4` for `m>=2`; at `m=6q+s` the difference is
`10q+(2,3,7,5,10,10)_s`.

For `j>=1`, `m_j>=4`. The initial seed therefore satisfies

\[
m_j+3\le y_0\le m_{j+1}-1.
\]

Monotonicity of `Z` and the two bounds propagate this interval:

\[
\boxed{\quad
m_{j+t}+3\le y_t\le m_{j+t+1}-1
\quad}\qquad(t\ge0).
\]

No zero-exit premise is needed for this algebraic shadowing statement.

## The reset lies in a precise selected-path gap

Apply one further `Z` update to the last interval and subtract one. At a
finite exit this gives

\[
\boxed{\quad
m_{j+t+1}+3\le A/2\le m_{j+t+2}-4.
\quad}
\]

Consequently `A` lies strictly after both the original node and any helper
at `m_(j+t+1)`, and strictly before the next original node at
`m_(j+t+2)`. Therefore

\[
\boxed{\quad \operatorname{rank}(A)=w_{j+t+2},\qquad A\notin\{L_i:i\ge0\}.\quad}
\]

The only omitted universal entry is `j=0`, where `m_0=1`, `y_0=3`, and
the zero phase exits immediately. Its reset is `A=14`; the surrounding
selected labels are `8,9,28`, so

\[
\operatorname{rank}(14)=4=w_2,
\]

and fourteen is not a selected creation label. Thus the rank formula
covers every nontrivial zero reset from a checkpoint.

Together with the immediate case, the two first-return types now satisfy:

| Reset type | Selected-set position of child `A` |
| --- | --- |
| Immediate, including zero-loop length zero | `A=L_(a+1)`, `rank(A)=a+1` |
| Nontrivial zero excursion from `a=w_j`, with `t+1` zero updates | `A` is in the gap before `L_(w_(j+t+2))`, `rank(A)=w_(j+t+2)` |

For the zero case,

\[
t+2\le \operatorname{rank}(A)-a\le2t+4.
\]

The lower and upper bounds simply sum the `t+2` intervening main costs.
There is no parity preservation: the even checkpoint fuel two resets to
478 after normalized zero states `13,34,90`, and
`rank(478)=w_5=9` is odd.

## Scope of the bridge

This determines the selected-set rank of each finite zero
reset using its actual zero-excursion length. It does not determine the
selected color at depth `A`, which is the next phase's outcome. In
particular, `rank(A)` being a main code boundary gives no separation: every
even integer lies at or between complete selected gadgets, so this
boundary fact is generic rather than special to reset ancestry.

No claim is made that two reset ancestors exclude H, that all zero phases
exit, or that these rank identities define an ordinal descent.
