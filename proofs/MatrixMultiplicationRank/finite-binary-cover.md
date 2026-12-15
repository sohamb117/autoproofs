# A finite binary cover of all rational formulas with at most 22 products

Every rational expression for ordinary \(3\times3\) matrix multiplication with at most 22 products determines a member of the finite family below. The family records binary points and binary subspaces in 17 polynomial degrees. Its tests use linear algebra over \(\mathbf F_2\), polynomial multiplication over that field, and the fixed multiplication tensor. They impose conditions even when several labels have the same reduction, a pair span loses dimension on reduction, or all three physical rank sums exceed 27. There is no bound on rational coefficient height or dyadic pole order.

This is a **necessary finite cover**, not an enumeration of rational algorithms. A rational formula with repeated or redundant terms is covered without changing any of its nonzero terms. There is a stronger test for a minimal formula.

## The finite objects

Fix the usual three nine-dimensional coefficient spaces \(A,B,C\) and matrix-unit coordinates. Write \(T\) for the binary multiplication tensor. For \(d=(d_A,d_B,d_C)\), let \(S_d\) be the vector space of polynomials multihomogeneous of degree \(d\) in three groups of nine variables. Use genuine homogeneous polynomials over \(\mathbf F_2\); polynomial multiplication does not replace a square by a linear monomial.

1. Choose \(9\le r\le22\) and \(r\) labelled triples \(p_i=(a_i,b_i,c_i)\) of nonzero binary nine-vectors. Repetitions are allowed. Zero products of an original expression can be omitted and reinserted at their original labels.
2. Use the downward-closed set \(D=\{d:0\le d_j\le2,\ d_A+d_B+d_C\le3\}\). For every subset \(J\subseteq[r]\) and every \(d\in D\), choose a binary subspace \(I_d(J)\subseteq S_d\). Put \(h_d(J)=\operatorname{codim} I_d(J)\). The largest ambient dimension is \(\dim S_{111}=729\), and \(\dim S_{210}=405\). Coefficients and annihilator pairings use the ordinary monomial basis.
3. Keep exactly the patterns satisfying the tests below. One literal enumeration takes the point triples in lexicographic order and the subspaces in reduced row-echelon form, rejecting a pattern as soon as a test on its assigned objects fails. There are at most
\[
 511^{3r}\,2^{\,2^r\sum_{d\in D}(\dim S_d)^2}
\]
candidate lists for fixed \(r\). This loose bound follows by padding each subspace basis to a square matrix with zero rows. It is not a proposed brute-force running time. Label relabelling can be factored out.

**Dimensions and labels.** Set \(I_d(\varnothing)=S_d\). Set \(I_d(\{i\})=\ker(f\mapsto f(p_i))\). For \(J\subseteq K\), require \(I_d(K)\subseteq I_d(J)\), and \(h_d(J)\le h_d(K)\le h_d(J)+|K\setminus J|\). Require
\[
 h_d(J\cup K)+h_d(J\cap K)\le h_d(J)+h_d(K),\qquad
 h_d(J)\le h_{d+e}(J)\quad(d+e\in D).
\]
In particular every \(I_d(J)\) vanishes on every binary point labelled by \(J\). The full-label values for \(100,010,001\) equal nine by the three flattenings of multiplication. These conditions allow the original rational evaluation ranks to be smaller than \(|J|\).

**Products across subsets.** For any subsets, including overlapping ones, require
\[
 \boxed{ I_d(J)\, I_e(K)\ \subseteq\ I_{d+e}(J\cup K) \quad(d,e,d+e\in D).}
\]
The left side is the linear span of products of polynomial basis elements from the two indicated subspaces. Taking \(K=\varnothing\) gives multiplication by the entire polynomial space. Taking two different singletons keeps information about distinct labels even when their binary points coincide.

**The target.** Require \(I_{111}([r])\subseteq T^\perp\) for the coefficient pairing. Require also that the annihilator of each full-label pair space \(I_{110},I_{101},I_{011}\) contain all nine corresponding slices of \(T\). These pair tests follow from the product and trilinear tests and can be applied first.

**Minimal formulas.** To cover all shortest formulas one can additionally require \(h_d(J)=|J|\) for every \(J\) whenever at least two components of \(d\) are positive. This includes the three pair degrees, all six permutations of \(210\), and \(111\). Consequently the 22-point minimal search has known subspace dimensions at every mixed degree on every subset. The general family uses the weaker dimensions above and covers nonminimal expressions as well.

## Why every rational formula occurs

Choose the local ring \(O=\mathbf Z_{(2)}\) with fraction field \(\mathbf Q\) and residue field \(k=\mathbf F_2\). In each of the three rational factors of each nonzero term divide by a coordinate of least dyadic valuation. This gives primitive vectors in \(O^9\), each having a unit coordinate. Keep the scalar product of the three removed factors in a separate rational weight \(\lambda_i\). Thus all point triples reduce to nonzero binary triples. The weights need not be integral.

For degree \(d\) and labels \(J\), evaluate the monomial basis at these primitive rational triples to obtain an integral matrix
\[
 E_d(J): O^{\dim S_d}\longrightarrow O^J.
\]
Define \(I_d(J)\) to be the **image of the integral kernel under coefficient reduction**. Its dimension can be proved without assuming the reduced evaluation matrix retains rank. In Smith normal form over the discrete valuation ring, an evaluation matrix with rational rank \(h\) has exactly \(h\) nonzero diagonal entries. The kernel consists of the free coordinates after those entries. The two basis changes are invertible over \(O\) and stay invertible modulo two, so its kernel image has binary codimension exactly \(h\), even if all nonzero diagonal entries are divisible by two. Reduction of an individual primitive point evaluation has the full singleton kernel: some monomial at the point is a unit, so one can correct any lift of a vanishing binary polynomial by a multiple of that monomial divisible by two.

Nesting is inherited from data on subsets. Submodularity is the dimension inequality for spans of the rational evaluation rows, and adding one row increases rank by at most one. For monotonicity as the degree increases, choose a rational linear form in the added variables nonzero at every listed point. Multiplying by it scales each evaluation row coordinate by a nonzero scalar and injects the old evaluation image into the new one. Iterate for any degree increment. The full rational first-factor lists span their nine-spaces because the multiplication tensor has nine independent slices on each axis. This also gives \(r\ge9\).

For the boxed condition, lift a polynomial in \(I_d(J)\) to one vanishing on every member of \(J\); further zeros are harmless. Independently lift a polynomial in \(I_e(K)\) to one vanishing on \(K\). Their product vanishes on the union, and its reduction is the required product. For the target test, a trilinear polynomial vanishing on all rational labels pairs to zero with the exact sum weighted by the \(\lambda_i\). The target itself has integral matrix-unit coefficients. Hence its pairing with the reduced polynomial remains zero. This argument never reduces the individual rational weights.

In a minimal formula each list of paired factor tensors is rationally independent: a dependence would allow one pair to be expressed through the others and its opposite factor to be distributed among them, deleting a product. Every subset of that pair list is independent. The degree-monotonicity argument now proves the asserted full ranks at higher mixed degrees.

## Two exclusions the cover already makes

Let \(P_{BC}\) be the span of the explicit binary pairs \(b_i\otimes c_i\), and let \(M_{BC}\) be the fixed nine-dimensional space of multiplication slices. Then
\[
 1\le\dim(P_{BC}+M_{BC})-\dim P_{BC}
 \le h_{011}([r])-\dim P_{BC}\le r-\dim P_{BC}.
\]
Indeed \(P_{BC}+M_{BC}\subseteq I_{011}([r])^\perp\). The first inequality uses Tomar's binary rank 23: if \(P_{BC}\) contained all slices, their coefficients in the given spanning pairs would assemble a binary formula with at most \(r\le22\) products. Thus every actual rational formula loses at least one **pair-span dimension on every axis pair**, even in the nonminimal case. The same calculation rejects any point list for which one of the three sums has dimension greater than \(r\). [Tomar, Theorem 1.1](https://arxiv.org/abs/2610.11823v3)

For a local example, suppose two labels reduce to the same triple \(p=(a,b,c)\). Their trilinear space \(I_{111}(\{i,j\})^\perp\) lies in
\[
 A\otimes b\otimes c\; +\; a\otimes B\otimes c\; +\; a\otimes b\otimes C.
\]
Indeed multiply a first linear form vanishing at label \(i\) by a second-axis form vanishing at label \(j\), then by an arbitrary third form. The boxed test kills all these monomials on the two-label space. Repeat on the other two pairs of axes. In bases starting with \(a,b,c\), the remaining basis tensors have at most one index away from the first coordinate, as displayed. For a minimal formula the two-label annihilator has dimension two and contains \(p\). For example the putative two-space spanned by \(e_0e_0e_0\) and \(e_1e_1e_1\) is impossible for a collision at \(e_0e_0e_0\), even though its dimension is correct and it contains the observed point. The same argument puts a pair of coincident projections in the affine tangent space of the corresponding two-factor Segre variety at degree \(110\).

## Every pair-basis complement must contain the missing directions

This additional finite test uses the same data and can be applied to all three axes. Write \(d_{BC}=r-\dim P_{BC}\). The preceding exclusion gives \(d_{BC}\ge1\). The binary tensor and the marked pairs determine the **nonzero** subspace
\[
 K_A=T(P_{BC}^\perp)\subseteq A,
\]
where \(T\) acts by contraction on the paired axes. Its dimension equals \(\dim(P_{BC}+M_{BC})-\dim P_{BC}\): the induced map into \((B\otimes C)/P_{BC}\) and the displayed contraction are transposes of each other.

For **every** subset \(I\) indexing a basis of \(P_{BC}\), take its complement \(J=[r]\setminus I\), of size \(d_{BC}\). Write \(U_J=I_{100}(J)^\perp\), a binary space of dimension at most \(d_{BC}\). Require
\[
 K_A\subseteq U_J,
 \qquad
 R_{\mathbf F_2}(T\bmod U_J)\le r-d_{BC}.
\]
In fact the quotient must have an expression with the *specific* independent pair vectors indexed by \(I\). This is a linear test, since its coefficients are uniquely determined by the pair vectors. Thus the first displayed inclusion already implies the rank test. For example, at defect two, any deleted pair of distinct binary first directions must span a plane containing the fixed space \(K_A\). If \(\dim K_A=2\), all such planes are identical.

For the proof, take the rational span of the primitive first factors indexed by \(J\) and intersect it with the ambient integral lattice. This is a direct summand over \(O\). Its binary reduction is \(U_J\) by an integral basis adapted to the rational span, or equivalently by the linear-degree evaluation kernel. Quotient the rational tensor and lattice by this summand. The terms in \(J\) disappear, and the pairs indexed by \(I\) have an invertible minor over \(O\) since they are independent upon reduction. An integral left inverse therefore extracts each remaining weighted projected first factor from the integral target. Reducing gives the claimed binary formula. In particular the same nonzero \(K_A\) is contained in the intersection of the spaces \(U_J\) for *all* basis complements.

### A shared linear residual for all three axes and every defect

The pair-basis conditions constrain more than the most negative pole. Define
\[
 V_A=\bigcap_J U_J
\]
over all complements to a basis of the binary \(BC\) pairs, and define \(V_B,V_C\) cyclically. Every pole has \(a_i\in V_A\). If its label belongs to \(J\), its reduction lies in \(U_J\) by definition; if the label is retained, integrality of its *weighted* projection forces its primitive projection to reduce to zero. Thus all poles lie among the labels
\[
 H_{\mathrm{possible}}=\{i : a_i\in V_A,\ b_i\in V_B,\ c_i\in V_C\}.
\]
In particular \(\dim V_A\le d_{BC}\), and the bounds hold simultaneously on the three axes.

Here is a linear test on the actual target, with sharper information from the individual possible poles. Choose a nonempty subset \(H\subseteq H_{\mathrm{possible}}\) of pole labels and binary coefficients \(w_i\), with \(w_i=0\) for \(i\in H\). Put \(P_{BC}(H)=\langle b_i\otimes c_i:i\in H\rangle\) and likewise on the other pairs. The following inclusion must hold for at least one choice:
\[
 \begin{aligned}
 0\ne E_w &=T-\sum_i w_i a_i b_i c_i,\\
 E_w &\in V_A\otimes V_B\otimes V_C
       + A\otimes P_{BC}(H)
       + B\otimes P_{AC}(H)
       + C\otimes P_{AB}(H).
 \end{aligned}
\]
All spaces are placed in \(A\otimes B\otimes C\) in the indicated factor order. Take \(w_i=1\) for terms of unit scalar weight and zero otherwise. The nonvanishing is forced by binary rank 23. For fixed \(H\), membership with the *same* \(w\) across all axes is a single binary linear system. One may first use the larger span formed with all possible poles and leave every \(w_i\) free for an inexpensive necessary test.

To prove the claim, an integral covector killing the rational span of a basis complement \(J\) satisfies \(\lambda_i f(A_i)\in O\) for **all** labels: the discarded factors vanish and the retained weighted projections were proved integral. Reductions of these covectors fill \(U_J^\perp\), since the saturated span is a direct summand. As \(J\) varies, their reductions span \(V_A^\perp\). Choose lifts of a basis of this annihilator with the same integrality property, by taking integral linear combinations, and extend them to an integral basis of the full dual. In the dual coordinates on the factor lattice, the complementary block to \(V_A\) of *each* pole of order \(h_i>0\) is divisible by \(2^{h_i}\). Do this independently on all three factor spaces. These are auxiliary basis choices for decomposing tensor coordinates; they do not impose any symmetry assumption on the target.

Expand each pole into inside and complementary components on the three axes. Terms with at least two complementary components have strictly positive valuation after multiplication by \(\lambda_i\). A term with only its first component complementary is integral and reduces into \(A\otimes(b_i\otimes c_i)\), and likewise cyclically. The sum of all-inside components is integral, because the target and all the other contributions are integral by now. Its reduction lies in the core \(V_A\otimes V_B\otimes V_C\). This proves the displayed inclusion, with the specific observed pairs of each pole, for arbitrarily large denominator exponents.

For example \(R(T\bmod K_A)\le r-d_{BC}\) by the definition of \(K_A\): after that quotient all slices belong to \(P_{BC}\), which has a basis of \(r-d_{BC}\) simple pairs. If \(d_{BC}=2\), \(K_A\) must have dimension two because a point quotient has rank at least 21 and \(r-2\le20\). Since every \(U_J\) contains \(K_A\) and has dimension at most two, all equal that **one binary plane determined by the marked pairs**. In particular if all three defects are two, all poles reduce inside three explicitly determined binary planes, and the displayed residual is supported on their \(2\times2\times2\) core together with the indicated single-axis displacements. This wholly non-unit case needs no physical saturation or small-deletion hypothesis.

### A defect of one forces an optimal point quotient

If \(d_{BC}=1\), the binary pair list has a unique nonempty dependency, supported on a circuit \(S\). Deleting any \(j\in S\) gives a basis. Hence \(U_{\{j\}}=\langle a_j\rangle=K_A\) for all such \(j\). Write \(a\) for its nonzero vector. Every binary point quotient of matrix multiplication has rank at least 21. Thus \(r=22\), the quotient by \(a\) has rank exactly 21, and each of the 21 retained terms survives. In particular at length at most 21 **every** pair defect is at least two. [Tomar, proof of Corollary 3.2](https://arxiv.org/html/2610.11823v3#S3.SS2)

In these actual physical bases, call a term a pole if the valuation of its primitive scalar weight is negative. **The poles are exactly the labels of first residue \(a\).** To see that the circuit labels are poles, let \(M\) be the set of labels of most negative valuation. Some negative valuation is necessary by binary rank 23. Clearing this valuation and reducing the tensor identity gives \(\sum_{i\in M}a_i b_i c_i=0\). For each first functional \(f\), the vector that has entries \(f(a_i)\) on \(M\) and zero elsewhere is a relation on the binary \(BC\) pairs. Some such vector is nonzero, and every active first vector is detected by a functional. The unique nonzero relation consequently has support exactly \(M\), so \(M=S\).

Choose \(j\in S\) and quotient by its **rational** first direction as in the complement proof. For \(i\ne j\), integrality of its weighted first image implies that a pole must reduce into \(\langle a\rangle\). Conversely if \(a_i=a\) and its weight were integral, the projected binary image would be zero, contradicting the optimal length 21. The chosen \(j\) is already a pole.

### Two or three unit defects

For example, suppose \(d_{AC}=d_{BC}=1\). Apply the preceding description on both axes. The poles are the set \(G\) with common first residue \(a\), and also the set with common middle residue \(b\). Its deepest labels \(S\) form the unique circuit of the \(c_i\) among \(i\in G\), because the corresponding middle-last pairs are \(b\otimes c_i\) and their full list has only one relation. Hence
\[
 |G|\le \min(10,d_{AB}+1).
\]
Indeed \(|G|-1\) of these last vectors are independent in a nine-space, and all \(AB\) pairs in \(G\) coincide. Deleting \(G\) therefore leaves an integral model in the chosen bases.

There is also a useful finite form of the group's residue. Choose \(j\in S\), normalizing all first and middle lifts in \(G\) to one at the respective unit pivot of \(j\). Denote the first and middle lifts of \(j\) by \(a^*,b^*\). Write the other lifts as \(a^*+\Delta a_i,b^*+\Delta b_i\). Their displacements are divisible by two and vanish at the respective chosen pivot. The complement argument for \(j\) on the first axis gives that every \(\lambda_i\Delta a_i\) is integral, since the pivot-zero complement identifies with the first quotient lattice. The same holds for \(\lambda_i\Delta b_i\) on the middle axis, as \(S\) is the deepest circuit on both pairs. Consequently the terms quadratic in the two displacements have positive valuation. Evaluating the integral sum on the two pivots shows that the weighted sum of last vectors is integral. The residue of the group thus has the form
\[
 abv+\sum_{i\in G\setminus\{j\}}\bigl(x_i b c_i+a y_i c_i\bigr),
\]
where the \(c_i\) displayed in the sum are independent. If \(s_x,s_y\) denote the span dimensions of the \(x_i,y_i\), its rank is at most \(1+s_x+s_y\) by matrix rank on each of the two sums. Binary rank 23 requires \(s_x+s_y\ge 22-r+|G|\).

If **all three defects are one**, the size bound and the top cancellation force \(|G|=2\). The remaining twenty products are integral. The displayed residue uses at most three simple products. All three are necessary and the residue is a transverse tangent: either dependent displacement pair on the first or middle axis, or dependence of \(v\) on the sole last direction, would give rank at most two. Thus a hypothetical formula without a feasible two-label deletion must have a binary pair defect of at least two in *every* physical lattice chart where the target reduces to standard binary multiplication. If two defects are one and the third is two, deleting at most three labels suffices. The cases with higher defects remain part of the finite cover.

## Why distinct residual points still need the full cover

Take independent first vectors \(e_0,e_1,e_2\), independent middle vectors \(b,b'\), and independent last vectors \(c,c'\), all integral coordinate vectors. Consider the three rational simple tensors
\[
 p_1=e_0 b c,\quad p_2=e_1(b+2b')c,\quad
 p_3=(e_0+e_1+2e_2)b(c+2c').
\]
The weighted sum \(H=(p_3-p_1-p_2)/2\) is integral. Its first flattening has rank three over \(\mathbf Q\): the three first vectors are independent, the three middle-last pairs are independent, and the three weights are nonzero. Thus the formula is minimal. All three residue point triples are distinct, yet their trilinear span is only \(\langle e_0bc,e_1bc\rangle\). Direct expansion gives
\[
 \bar H=e_2bc+(e_0+e_1)bc'+e_1b'c.
\]
This tensor lies outside that span. It belongs to the annihilator of the reduced integral trilinear kernel, which has dimension three. In fact \(e_0bc,e_1bc,\bar H\) are a basis of that annihilator.

The special support in this example consists of three distinct reduced points. Taking the trilinear equations of just those points would give codimension two, whereas the limit of the rational trilinear kernels has codimension three. Even handling collisions within each individual residue point would miss this dependence across different points. This example uses its own small target tensor, so it tests the reduction rule independently of any conjecture about matrix multiplication.

## High-defect, nonsaturated patterns really survive at every finite precision

For every \(N\ge1\) there is a rational tensor \(T_N\ne T_{\mathbf Q}\) congruent to the integer multiplication tensor modulo \(2^N\), whose exact rational rank is 22. It has a minimal 22-product formula in which **all 66 physical factor matrices are invertible over the rationals** and all three primitive binary pair defects are at least two. Thus this part of the finite cover is nonempty. Distinguishing exact rational multiplication from nearby tensors is essential.

Schönhage's 21-product approximation gives a rational Laurent-polynomial decomposition of a tensor \(M(\epsilon)\) whose coefficient array belongs to \(T_{\mathbf Q}+\epsilon\mathbf Z[\epsilon]^{729}\). In particular the actual sum is polynomial despite the negative powers used by individual terms. The explicit formula uses six products of each of two off-diagonal types and three products of each of three diagonal types. Set \(\epsilon=2^N\). This gives a length-21 rational formula for an integral tensor congruent to the desired one modulo \(2^N\). Its three binary pair defects are at least two: the point-quotient proof above uses only integrality of the sum and its binary reduction, and a defect of one would require at least 22 terms. The specialized 21 labelled terms are nonzero, as directly seen from the formula. [Schönhage, *Partial and Total Matrix Multiplication*](https://doi.org/10.1137/0210032) · [Explicit equations, Algorithm 2, page 3](https://courses.grainger.illinois.edu/cs598tmc/fa2020/notes/MM_notes.pdf)

Adjoin one nonzero coordinate product with coefficient \(2^N\). This retains the congruence and cannot decrease any of the three pair defects: one more pair increases a span dimension by at most one. Now vary the 22 rational triples in a sufficiently small product of dyadic balls around their factor coordinates, absorbing the weights into individual factors. Both the output congruence and every primitive binary factor remain fixed throughout this neighborhood. This uses continuity of the polynomial summation map, and local constancy of the projective residue at each nonzero factor.

It remains to guarantee exact rank 22 in that neighborhood. Over an algebraic closure of \(\mathbf Q\), let \(S_j\) be the Zariski closure of sums of at most \(j\) simple tensors in the 729-dimensional affine tensor space. The cone of simple tensors has dimension 25, so \(\dim S_{21}\le525<729\). Moreover \(S_{22}\ne S_{21}\). Equality would make \(S_{21}\) stable under addition of each simple tensor, by continuity of translation and the definition by closure. Since the simple tensors span, it would then be the entire space. Thus the preimage of \(S_{21}\) under the 22-term summation map is a proper closed subset of parameter space. The conditions that any one physical matrix be singular, or that the sum equal the exact target, also give proper closed subsets. A product of nonempty dyadic balls in rational affine coordinates is Zariski dense, by the univariate root bound applied one coordinate at a time. Choose a rational list outside that finite union. Its sum \(T_N\) has rank at most 22 by its given formula and even geometric border rank greater than 21 by construction. Its physical rank sums are all 66, while the three pair defects are unchanged.

The polynomial-kernel and residual tests above require only that the candidate tensor be integral and have binary reduction \(T\). The tensors just constructed therefore supply actual patterns for the **minimal-22** family, even with maximal nonsaturation on all physical axes. Since the family is finite, some single pattern occurs for unbounded \(N\). This does not give an exact rational formula for \(T_{\mathbf Q}\). In particular no bound on pole orders has been imposed that would make the rational factor parameters compact.

## What survives the finite test

Passing these tests does not produce a rational lift. Even subset dimension data encode field-sensitive representability. For example, the seven nonzero vectors of \(\mathbf F_2^3\) give a Fano-plane matroid. Their ranks and polynomial evaluation kernels over \(\mathbf F_2\) satisfy the subset and product axioms. A rational list with the same first-axis ranks on every subset would represent that matroid. To see the obstruction, normalize three independent vectors to \(e_1,e_2,e_3\) and two others to \(e_1+e_2,e_1+e_3\). Two incidences force the seventh direction to be \(e_1+e_2+e_3\), then the sixth to be \(e_2+e_3\). But the determinant of the three pairwise sums is \(-2\) over the rationals, while those directions are dependent over \(\mathbf F_2\). This example concerns the incidence axioms; it does not purport to satisfy the three-by-three multiplication target.

The covering proof is elementary over \(O\); multigraded border apolarity provides related necessary tests for tensor border rank. Here retaining every labelled subset and cross-subset product also records coincident binary points without requiring the special homogeneous ideal to be saturated. The 17-degree truncation is deliberate. Deciding whether some pattern lifts to rational triples with the prescribed evaluations and rational weights realizing all 729 coefficients is still open. No enumeration of this entire family or exclusion of all its members is claimed. [Buczyńska and Buczyński, multigraded apolarity](https://arxiv.org/abs/1910.01944) · [Conner, Harper and Landsberg, low-degree tests](https://arxiv.org/abs/1911.07981)
