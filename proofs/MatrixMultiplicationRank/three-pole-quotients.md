# Two point quotients of a three-pole reduction

Suppose an exact rational formula has length \(r\le 22\), exactly three simple summands have negative valuation in a common dyadic lattice model, and those three have the same pole order. Then **\(r=22\), and all nineteen ordinary summands survive reduction and projection at each of the two common factor directions**. The three-pole residue has multilinear dimensions either \((2,3,3)\) or \((3,3,3)\), after cyclically permuting axes. Its binary rank is respectively four or five.

Write \(P=\langle p,q\rangle\) for the two-dimensional span of the three leading directions on the varying axis. The two common directions on the other axes are \(y,z\). The residue is
\[
 D=A\otimes y\otimes z
 +p\otimes b_1\otimes z+q\otimes b_2\otimes z
 +p\otimes y\otimes c_1+q\otimes y\otimes c_2 .
\]
All vectors and quotients below are over \(\mathbf F_2\). Write \(R(S)\) for the rank of matrix multiplication after projecting one specified axis modulo \(S\). Every one-dimensional \(S\) has \(R(S)\ge21\). [Three-pole reduction](three-poles.md) · [Tomar, proof of Corollary 3.2](https://arxiv.org/html/2610.11823v3#S3.SS2)

Project the second axis modulo \(y\). The surviving part of \(D\) is \((p\otimes\bar b_1+q\otimes\bar b_2)\otimes z\). Its rank is the matrix rank of the parenthesis, at most two. Together with the \(r-3\) ordinary terms this gives \(21\le(r-3)+2\le21\). Equality forces \(r=22\), all nineteen ordinary terms to survive, and \(\bar b_1,\bar b_2\) to be independent. Projection of the third axis modulo \(z\) gives the same conclusion for \(\bar c_1,\bar c_2\). In particular \(R(\langle y\rangle)=R(\langle z\rangle)=21\).

If \(A\in P\), its two coefficients may be absorbed into \(b_1,b_2\) along \(y\), giving a four-product expression. The binary rank 23 of the target forces rank at least \(23-19=4\) for the residue. Its first-axis flattening has rank two because the two independent \(\bar b_i\) appear with coefficients \(p,q\). If \(A\notin P\), the three independent vectors on each axis identify \(D\), up to choice of axes and bases, with multiplication in \(F[u,v]/(u,v)^2\) at \(F=\mathbf F_2\). Its rank is exactly five. For the lower bound, in any bilinear formula two input forms have independent restrictions to the two-dimensional radical by concision. A single input with scalar part one kills both. This input is a unit, so the other products must still span the three-dimensional output. Five coordinate products attain equality. The argument works over every field. [Lean proof](ThreePoleSquareZero.lean) · [Binary rank theorem](https://arxiv.org/abs/2610.11823v3)

## Restrictions on all three physical axes

On the varying axis, projection by \(P\) leaves just \(\bar A\otimes y\otimes z\). Hence \(R(P)\le20\), and \(R(P)\le19\) if \(A\in P\). If every nonzero matrix in \(P\) has physical rank two, then \(A\notin P\): all four such plane classes, 484, 485, 486 and 489, have respective certified lower bounds 20, 21, 20 and 20. Class 485 is excluded even when \(A\notin P\). In particular the residue has full local rank five whenever the three leading matrices on the varying axis all have rank two. This includes the case of an optimal model with three maximal nilpotent cycles when all other summands are integral. [Class table](https://github.com/tejasvi/rank333-f2/blob/ecc17abf9983c6b3f94d538a0374131e548f548a/lean/RT/K3eD_Cls.lean) · [Table encoding](https://github.com/tejasvi/rank333-f2/blob/ecc17abf9983c6b3f94d538a0374131e548f548a/lean/RT/Defs.lean) · [Optimal three-term pencil](optimal-poles.md)

On either common axis let \((s,U)=(y,\langle y,b_1,b_2\rangle)\) or \((z,\langle z,c_1,c_2\rangle)\). Then \(\dim U=3\), \(R(U)\le19\), and **every plane \(L\) through \(s\) in \(U\) satisfies \(R(L)\le20\)**. Indeed projection by \(U\) kills the entire residue. Modulo \(L\) the two surviving vectors \(\bar b_1,\bar b_2\) (or \(\bar c_1,\bar c_2\)) span only a line, so the projected residue is a single simple product.

Consequently neither common-axis three-space can belong to classes **452, 467 or 468**. Their respective tabulated quotient lower bounds are only 18, 19 and 19. Each is excluded because its seven possible centers are covered by three forbidden planes of rank at least 21, as follows. The integer masks use row-major matrix entries with bit zero at \(e_{11}\).

| Three-space class | Nonzero elements | Three covering planes |
|---:|---|---|
| 452 | 10, 20, 30, 35, 41, 55, 61 | {10,20,30}, {10,35,41}, {10,55,61} |
| 467 | 10, 84, 94, 163, 169, 247, 253 | {10,84,94}, {10,163,169}, {10,247,253} |
| 468 | 10, 84, 94, 164, 174, 240, 250 | {10,84,94}, {94,164,250}, {94,174,240} |

`ThreePoleFlags.covered` checks every center, invertibility of the nine pairs of change-of-basis matrices and identification of each covering plane with class 485, 487 or 490, optionally after transposition. `ThreePoleSquareZero.rank_ge_five` proves the algebra rank lower bound over every field. Both pass Lean 4.19 with the standard axioms. The quoted matrix-multiplication quotient lower bounds are external. The projection arguments and their application to a rational formula are written proofs. The full rational rank remains open. [Flag certificates](ThreePoleFlags.lean) · [Tomar, Table 1](https://arxiv.org/html/2610.11823v3#S3.SS3)
