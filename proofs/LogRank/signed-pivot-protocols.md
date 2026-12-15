# Dense corners from signed rectangles

Let \(M\) be a finite Boolean matrix of real rank \(r\). A small average number of suitably reoriented signed rectangles on a restriction gives a dense subrectangle with a disjoint cover. The construction allows arbitrarily many active negative terms in the original decomposition. A separate block criterion gives an exact protocol when partial recombinations of the block coordinates have bounded second moment. Neither estimate currently follows from real rank alone.

## Converting a signed decomposition on one rectangle

On a nonempty rectangle \(P\times Q\), write one output color of \(M\) as a sum of \(s\) signed rectangles. Let \(a_i,b_i\) be the fractions of rows and columns using term \(i\). Define its score \(\lambda\) by summing the following contributions.

| Coefficient | Contribution |
|---|---|
| \(+1\) | \(\min(a_i b_i,(1-a_i)(1-b_i))\) |
| \(-1\) | \(\min(a_i(1-b_i),(1-a_i)b_i)\) |

**Dense disjoint cover.** If \(\lambda\le k\) for a nonnegative integer \(k\), some \(L\times S\subseteq P\times Q\) has relative area at least \(1/[2(2k+3)]^2\). On this cell the chosen output color has a disjoint 1-cover using at most \(\binom{s}{t}\) labels for some \(0\le t\le4(k+1)\). The restriction may have inputs with many cancelling terms throughout.

For each term, select the cheaper orientation that makes its coefficient positive. Let \(J(x,y)\) count the active reoriented terms and \(F\) denote the chosen output color. The orientation gives integer offsets \(u(x),v(y)\) with \(J=F+u+v\) and \(\mathbb E[J]=\lambda\). Shift the two offsets to nonnegative integer levels with sum \(J+1-F\). Each level has mean at most \(k+1\). Keeping a frequent low level on each side gives the claimed density. If the two fixed levels sum to \(t\), then \(J=t-1\) on zeros and \(J=t\) on ones. The \(t\)-element subsets of active labels therefore supply the disjoint cover, including the constant-one case \(t=0\). [SignedPivot.lean](SignedPivot.lean), [SignedPivotLevels.lean](SignedPivotLevels.lean), [SignedPivotCover.lean](SignedPivotCover.lean)

Reversing all signs and adding a constant term represents the opposite color. The two scores sum to \(\sum_i\min(a_i,1-a_i,b_i,1-b_i)\). Thus a total of at most \(2k\) guarantees a score of at most \(k\) in one color, using at most \(s+1\) terms. [SignedPivotMinority.lean](SignedPivotMinority.lean)

One example starts with the identity matrix and appends an all-ones column. Replace each positive rectangle \(R_i\times C_i\) in its row cover by \(X\times C_i-R_i^c\times C_i\). Every row in the appended column activates \(n-1\) negative terms, yet the score is at most one on every restriction. More generally, the same replacement has hereditary score at most one for every disjoint positive cover. This example distinguishes two properties of a supplied decomposition. [SignedPivotEmbedding.lean](SignedPivotEmbedding.lean)

## From a corner to communication

Assume \(s\le2^\ell\) and put \(h=4\ell(k+1)+1\) and \(E=\lceil\log_2[2(2k+3)]^2\rceil+h(2h+1)\). One low-score decomposition gives a monochromatic rectangle of relative area at least \(2^{-E}\). The proof runs the clique-versus-independent-set protocol on the dense disjoint cover and takes a largest transcript rectangle.

If **every** restriction admits a signed decomposition within these budgets, and \(r+1\le2^d\), the verified deterministic communication bound is
\[
  8(E+d+1)(d+1)+2.
\]
The witnesses and choice of output color can change with the restriction. When \(k,\ell\) are polylogarithmic in \(r+2\), the bound is polylogarithmic in \(r+2\). The open step is to supply such a decomposition on every restriction, or to obtain comparably large rank-decreasing rectangles by another argument. The [affine-plane family](affine-rank-corners.md) rules out a constant universal relative area for rank-halving corners. Its obstruction leaves inverse-quasipolynomial area possible. [SignedPivotProtocol.lean](SignedPivotProtocol.lean)

## A global test on row recombinations

Suppose \(M(x,y)=a(y)+\sum_i H_i(p_i(x),y)\) with integral \(H_i\), finite row alphabets \(T_i\), and a baseline row \(x_0\). Write \(\delta_i=H_i(p_i(x),y)-H_i(p_i(x_0),y)\). If the baseline with just block \(i\) replaced by \(p_i(x)\) gives a Boolean value for every \(i,x,y\), at most one \(\delta_i\) is nonzero on any entry. The labels \((i,p_i(x))\) give a disjoint cover of \(M(x,y)\mathbin{\mathrm{xor}}M(x_0,y)\). If \(1+\sum_i|T_i|\le2^h\), the protocol costs at most \(1+h(2h+1)\) bits. The extra bit identifies the baseline entry. Closure of the actual row set under these single-block replacements suffices. [SignedBlockIsolation.lean](SignedBlockIsolation.lean), [SignedBlockProtocol.lean](SignedBlockProtocol.lean)

For a quantitative variant, use unbiased pairwise independent masks \(w\) of the blocks. For each \(x,y\) the tested integer is \(z_w=M(x_0,y)+\sum_{i:w_i=1}\delta_i\). These tests can use Walsh characters on at most \(2(b+1)\) equally likely seeds for \(b\) blocks. The exact identity
\[
  \mathbb E_w(2z_w-1)^2
   =\bigl(M(x_0,y)+M(x,y)-1\bigr)^2+\sum_i\delta_i^2
\]
shows that a pointwise second-moment bound \(K\) gives \(\sum_i|\delta_i|\le K\). Here the expectation is over masks for each fixed entry. Some tested integers may lie outside \(\{0,1\}\) when \(K>1\). [BlockWalshDesign.lean](BlockWalshDesign.lean), [SignedBlockMasks.lean](SignedBlockMasks.lean), [SignedBlockEnergy.lean](SignedBlockEnergy.lean)

Threshold witnesses count \(\sum_i|\delta_i|\) exactly using at most \(\lfloor\sqrt K\rfloor\sum_i|T_i|\) labels. At most \(K\) witnesses are active together. The parity of the computed count equals the parity of \(M(x,y)-M(x_0,y)\), so Bob's baseline bit gives the answer. If the label count is at most \(2^\ell\), set \(j=\ell K+1\). The global protocol costs at most \(1+Kj(2j+1)\) bits. A direct bound \(\sum_i|\delta_i|\le K\) also suffices, using \(K\sum_i|T_i|\) labels. The remaining structural question is whether low-rank Boolean matrices admit sufficiently small alphabets and variation on appropriate restrictions. [SignedBlockThreshold.lean](SignedBlockThreshold.lean), [BoundedWitnessProtocol.lean](BoundedWitnessProtocol.lean), [SignedBlockRobustProtocol.lean](SignedBlockRobustProtocol.lean)

## References and proof components

The signed rectangle formulation and its relation to log-rank are due to Lianna Hambardzumyan, Shachar Lovett and Morgan Shirley. [The Log-Rank Conjecture: New Equivalent Formulations](https://arxiv.org/abs/2510.02583)

The formalized disjoint-cover protocol follows Mihalis Yannakakis's clique-versus-independent-set method. The bounded-intersection routine successively tests subsets of witnesses, following the bounded-ambiguity approach of Mauricio Karchmer, Ilan Newman, Michael Saks and Avi Wigderson. The exact-count protocol and its explicit bound above are the versions used here. [Yannakakis, JCSS 1991](https://doi.org/10.1016/0022-0000(91)90024-Y), [Karchmer et al., JCSS 1994](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/SAKS/KCOVER/JOURNAL/kcover.pdf), [UnambiguousCoverProtocol.lean](UnambiguousCoverProtocol.lean), [ProtocolRefine.lean](ProtocolRefine.lean)
