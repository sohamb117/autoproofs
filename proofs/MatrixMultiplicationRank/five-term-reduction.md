# A distinguished pole in a five-term block

Suppose a rational length-22 formula has the zero-diagonal atomic grid, the three normalized transitions are units at two, and the nine atomic singleton terms are integral. **At least six of the seven terms outside the atomic families are nonintegral.** This strengthens the previous bound of five. [Four-term reduction](four-term-reduction.md)

Suppose two outside terms were integral. They reduce to ordinary simple tensors or zero. The remaining five have integral sum. By the four-term result at least one has a pole. Designate such a term and write it as \(2^{-d}a\otimes b\otimes c\), with \(d>0\) and all three factors integral and primitive over \(R=\mathbb Z_{(2)}\). Their binary reductions are nonzero in the six physical coordinates left after the atomic tests. The six inputs are part of an integral basis and every outside factor annihilates the other three inputs.

## Three planes using the same four rational summands

On each physical input axis, select a two-dimensional rational plane annihilating the factors of the other four summands in this block. Its intersection with the integral input lattice is saturated and reduces to a two-dimensional binary plane. On the first integral plane the five-term block equals the distinguished term. Since the block is integral and \(b,c\) have unit entries, \(a\) takes values divisible by \(2^d\) throughout that plane. In particular \(\bar a\) vanishes on the reduced plane. The residual contribution there is

\[
\alpha\otimes\bar b\otimes\bar c,
\]

where \(\alpha\) is the reduction of the integral functional \(a/2^d\) restricted to the plane. The other two planes similarly give \(\bar a\otimes\beta\otimes\bar c\) and \(\bar a\otimes\bar b\otimes\gamma\). The three divided plane labels may be zero. This argument accommodates every positive pole order.

The pencil enumeration from the four-term calculation applies without changing its 651 planes or its ordinary rank-one matrix lookup. Each plane sees two ordinary terms and one term with an arbitrary divided label in the restricted axis. The other two factors in the distinguished slot are the *same primitive factors* on every plane where they occur. Thus the 12,643,359 compatible labelled triples of full physical factor lists still cover all cases. Mark one common nonzero slot as distinguished. For a candidate plane on each axis, require its actual primitive factor to vanish throughout the plane; retain every divided label occurring in the pencil records. The two ordinary labels are evaluated on the plane as before. The combined boundary linear system uses all three choices of divided labels and one common list of singleton coefficients.

| Stage | Count |
| --- | ---: |
| Labelled triples with a designated nonzero slot, before plane matching | 37,930,059 |
| With a matching plane on every axis | 271,284 |
| Compatible labelled triples, divided labels and planes | 164,178 |
| Coefficient assignments including all singleton solutions | 181,458 |
| Distinct pairs of four-dimensional cores | 43,177 |

## Removing the designated rational summand

Take the first-axis annihilator of \(a\). Its reduction is the full binary hyperplane \(\bar a^\perp\). Indeed normalize an integral pivot vector \(e\) so that \(a(e)=1\). If an integral test \(v\) reduces into the hyperplane, then \(v-a(v)e\) reduces to the same test and annihilates \(a\) exactly. Lean checks the correction over a commutative ring. The integral value of the five-term block on any lifted tests in this annihilator is the sum of at most four rational simple tensors. Therefore its binary restriction to any four inputs on each axis must satisfy the four-product Koszul bound. [Lean lifting and rank lemmas](HollowFour.lean)

Here is the particular necessary restriction used in the replay. Within the distinguished first plane choose a nonzero line killing its divided label \(\alpha\). The entire five-term block vanishes on this line after reduction. Inside \(\bar a^\perp\) extend the line to a basis and keep the other four vectors as first-axis tests. On the second and third axes retain four standard inputs extending their two selected planes to bases. Evaluate the five-term block by subtracting **only the two ordinary terms** from the completed residual. This yields a \(4\times4\times4\) core that must lift to rank at most four. Repeat cyclically with the annihilator of \(b\) to get a second necessary core. The projections are applied to the integral five-term sum, so replacing the test lifts by representatives in the exact rational annihilator preserves the reduced entries even when the individual summands have poles.

Every distinct core pair has an invertible 13-by-13 minor in the first Koszul matrix of at least one member. The independent Python replay verifies a matrix inverse for the minor. It uses the first member for 43,063 pairs and the second for the remaining 114. The universal four-product bound is twelve. The case enumeration is external to Lean, as are the lattice and specialization arguments assembling the result. [C++ enumeration](replays/atomic-grid/hollow_four.cpp) · [Python minor checks](replays/atomic-grid/hollow_four_koszul.py)

```sh
c++ -std=c++20 -O3 proofs/MatrixMultiplicationRank/replays/atomic-grid/hollow_four.cpp -o /tmp/hollow-four
/tmp/hollow-four /tmp/hollow-five-cores.txt --five
python3 proofs/MatrixMultiplicationRank/replays/atomic-grid/hollow_four_koszul.py /tmp/hollow-five-cores.txt --five
```

Six or seven nonintegral outside terms remain possible under these assumptions. Nonintegral atomic singleton terms, nonunit transition parameters and the unrestricted rational rank remain open.
