# Three unequal poles and the remaining cubic case

Suppose a dyadic lattice model of a rational formula with \(r\le22\) products has exactly three nonintegral terms. Use the valuation ring of a totally ramified finite extension of \(\mathbf Q_2\), with uniformizer \(\pi\), valuation \(v(\pi)=1\) and residue field \(\mathbf F_2\). Exactly two terms have maximal pole order if the three orders are unequal. Write their orders as \(k,k,\ell\), where \(k>\ell>0\). The two deepest terms have the same projective residue in all three factors, because their nonzero principal tensors cancel.

* If the third term has a different projective residue, the three-term residue has the [square-zero form](three-pole-quotients.md). All its point and plane restrictions apply, including \(r=22\).
* If all three projective residues coincide, **the shallow pole order \(\ell=1\) is impossible**. More generally the residue either has the square-zero form or is a restriction of multiplication in \(\mathbf F_2[t]/(t^3)\). In the cubic case \(\ell\) is even, and the three projective displacements specified below all have valuation \(\ell/2\). At most one of the three axes can be compressed to dimension two.
* Consequently, if \(r\le21\) and deletion of any three labels permits an integral model, then **\(r=21\)**, precisely the coalesced cubic case occurs, and \(T\) is a sum of eighteen ordinary binary products and the full three-dimensional cubic multiplication tensor. In particular \(T\) also has a decomposition into **twenty ordinary binary products and a transverse tangent tensor**. Any complete exclusion of that binary tangent target would apply to this length-21 rational case as well.

Only the restrictions stated here follow. The existence of the full cubic configuration, its lift to characteristic zero, and unrestricted rational rank 22 remain open.

## The third residue differs

Put \(d=\pi^{k-\ell}\), \(e=\pi^\ell\). After clearing \(de\), the three terms are two unit-weight primitive products and \(d\) times a unit-weight primitive product, with total divisible by \(de\). Choose one unit pivot in each of the common residual factors of the first two and normalize the pivot coordinates to one, keeping the scalars as weights. The first two products cancel modulo \(d\). Evaluation at the three pivots shows that their weights are opposites modulo \(d\); varying one coordinate proves their normalized factor vectors are equal modulo \(d\) on each axis.

If the third term differed from the first on two axes modulo \(\pi\), choose a functional on each of those axes killing the first factor exactly and taking a unit on the third. This is possible by a unit two-coordinate minor. Their evaluation on the second term is divisible by \(d^2\). A functional on the remaining axis taking a unit on the third term then gives a contradiction after division by \(d\) and reduction modulo \(\pi\). Thus precisely one axis differs, say the first. Normalize the two shared pivots in all three terms, absorbing weights into the first factors \(x_1,x_2,d x_3\). The residues of \(x_1,x_3\) are independent.

At the two pivots \(x_1+x_2+dx_3=deA\). On varying one common-axis coordinate, a unit minor of \(x_1,x_3\) gives
\[
 y_1-y_2=de b_1,\qquad y_3-y_2=e b_3,
 \qquad z_1-z_2=de c_1,\qquad z_3-z_2=e c_3 .
\]
Expanding at \(y_2,z_2\) and dividing by \(de\) leaves the five square-zero terms plus corrections with coefficients \(de\) and \(e\); both corrections vanish in the residue. [Lean proof of the two rates and residue](ThreePoleUnequal.lean)

## All three residues coincide

Normalize the same three pivot coordinates to one in every term. Divide out the first weight, a unit. Denote the second term's factors by \(x,y,z\), the differences of the third term's factors from them by \(a,b,c\), and the third term's normalized weight by \(dh\), with \(h\) a unit. All three differences lie in \(\pi\) times their respective lattices and vanish at the chosen pivots. The all-pivot and one-free-coordinate equations give the second weight \(de\tau-1-dh\) and the three first-term factors
\[
 x-dha+deu,\qquad y-dhb+dev,\qquad z-dhc+dew .
\]
Here \(\tau,u,v,w\) are integral. The full numerator is
\[
 de(\tau xyz+J)+dh(1+dh)(abz+ayc+xbc)
       +dh(1-d^2h^2)abc ,
\]
with products read as outer products. The integral \(J\) reduces to \(uyz+xvz+xyw\). To see this, replace the three factors containing \(deu,dev,dew\) in succession and divide their telescoping difference by \(de\). The coefficient identity and its pivot specialization are kernel checked. [Taylor identity](ThreePoleCollision.lean)

Evaluation at the third pivot makes \(c=0,z=1\). Cancel \(d\); the unit \(h(1+dh)\) then shows that all entries of \(a\otimes b\) are divisible by \(e\). The other two pivots give the analogous pair divisibilities. Let \(s_A,s_B,s_C\) be the minimum coordinate valuations of \(a,b,c\), taking infinity for zero. All pairwise sums are at least \(\ell\), so the cubic term divided by \(de\) vanishes modulo \(\pi\). A quadratic term survives precisely when the corresponding pairwise sum equals \(\ell\).

Draw an edge for each such equality. The unscaled factors reduce to \(x_0,y_0,z_0\). For each vertex incident to an edge, division of its displacement by the indicated power of \(\pi\) gives a nonzero binary vector \(x_1,y_1\) or \(z_1\), independent of its base because its pivot is zero. Write \(x_2,y_2,z_2\) for the three tangent corrections, absorbing \(\tau\) into \(x_2\). The block always contains the tangent expression \(x_2y_0z_0+x_0y_2z_0+x_0y_0z_2\), to which one adds exactly the edge terms among \(x_1y_1z_0,x_1y_0z_1,x_0y_1z_1\).

An isolated vertex is impossible. Projecting its axis modulo its base leaves at most one product of the block, so the entire projected tensor would have rank at most \(r-2\le20\). All binary matrix-multiplication point quotients have rank at least 21. Since \(s_i\ge1\), this proves the claim for \(\ell=1\). With two edges, reorder the axes with the shared vertex first. Its base and first displacement are the two independent leading vectors of the five-term square-zero form, and its tangent correction is the extra vector \(A\). Thus the [square-zero conclusions](three-pole-quotients.md) apply directly. [Point bound](https://arxiv.org/html/2610.11823v3#S3.SS2)

With three edges, \(s_A=s_B=s_C=\ell/2\). The residue is
\[
 H=\sum_{i+j+k=2}x_i\otimes y_j\otimes z_k .
\]
This is the coefficient-of-\(t^2\) form for three polynomials multiplied modulo \(t^3\). Nondegeneracy of the pairing given by that coefficient identifies the full form with the multiplication tensor. If the second correction on one axis belongs to the span of its base and first displacement, the block uses at most four products; if this happens on two axes it uses at most three. Explicit formulas work over every commutative ring. Since \(T\) has binary rank 23 and there are \(r-3\) other products, two such compressions are impossible at \(r\le22\). [Product identities](CubicPoleRank.lean) · [Binary rank theorem](https://arxiv.org/abs/2610.11823v3)

## A feasible triple deletion at length at most 21

A model produced by deleting three labels has at most three nonintegral terms. Zero, one or two cannot occur at length at most 21 by binary rank and the [two-pole tangent bound](deleting-poles.md). For exactly three, the equal-order case, the unequal case with distinct residues, and the two-edge case all give the square-zero form, which requires \(r=22\). In the remaining triangle case the full block uses at most five products. Thus \(23\le r-3+5\le23\). Every one of the eighteen ordinary products survives, and a single compressed axis would already give too few products. Hence the full block occurs.

Over \(\mathbf F_2\) put \(X=x_2+x_1+x_0,\;Y=y_2+y_1,\;Z=z_2+z_1\). Direct expansion gives
\[
 H=Xy_0z_0+x_0Yz_0+x_0y_0Z
   +(x_0+x_1)(y_0+y_1)(z_0+z_1)+x_1y_1z_1 .
\]
The first three terms form a transverse tangent tensor because the three-dimensional factor lists are independent. The last two join the eighteen ordinary products. In particular the [class-479 tangent exclusions](tangent-quotient-lift.md) apply. In the cubic coordinates, projection modulo \(\langle x_0,x_1\rangle\) leaves only \(\bar x_2y_0z_0\), so this distinguished plane must have quotient rank at most 19 on every axis. The whole three-space has quotient rank at most 18. [Checked tangent identity](CubicPoleRank.lean)

Lean 4.19 checks the unequal square-zero chart, the coalesced Taylor identity and pair divisibility, the triangle arithmetic, the three product-count identities and the tangent-plus-two identity. Tomar's binary rank and quotient bounds are external. The normalization, valuation argument and assembly into statements about rational formulas are given above in writing.
