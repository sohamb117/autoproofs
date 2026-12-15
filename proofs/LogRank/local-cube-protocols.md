# A protocol from projected Boolean profiles

Let \(M\) be a Boolean communication matrix of ordinary real rank \(r\). Select \(r\) actual columns forming a basis. The bits of those columns at row \(x\) form a word \(z(x)\in\{0,1\}^r\). Each column \(y\) has real coefficients \(w_y\) with \(M(x,y)=w_y\cdot z(x)\). Write \(D_y=\operatorname{supp}(w_y)\), and let \(F_y\) be the set of distinct restrictions of the observed words to \(D_y\).

If \(2^{|D_y|}\le H |F_y|\) for every column, set \(k=\lfloor(8H^2-2)/3\rfloor\) for \(H\ge 1\). Bob can name his column and Alice can announce its entry in at most
\[
 k\bigl(\lceil\log_2(r+1)\rceil+1\bigr)+1
\]
bits. The density test uses a different projected cube for each column. It also works with a public dictionary of Boolean functions that need not occur as columns, with its size in place of \(r\). [Protocol](LocalCubeProtocol.lean) · [Column count](SparseBooleanDictionary.lean)

## From two levels to small support

All words in \(F_y\) give one of two weighted sums, zero or one, with every coefficient in the projection nonzero. Complement each coordinate with negative weight. Each level is now an antichain, so Sperner's theorem bounds it by the largest binomial layer. For \(s=|D_y|\),
\[
 |F_y|\le 2\binom{s}{\lfloor s/2\rfloor},\qquad
 2^s\le 2H\binom{s}{\lfloor s/2\rfloor}\implies 3s+2\le 8H^2.
\]
The second implication uses the recurrence for the central binomial coefficient. At most \(\sum_{i=0}^k\binom ri\) supports occur. For each fixed support, all corresponding columns lie in a subspace of dimension at most \(k\) and take only the values zero and one, giving at most \(2^k\) distinct columns. [Sperner count](CubeSliceCount.lean) · [Binomial estimate](CubeSliceInverse.lean)

The quadratic dependence of the **support bound** on \(H\) is necessary. For any positive integer \(t\), take \(H=2t\), \(m=t^2\), and row labels from the two layers of sizes \(m,m+1\) in the \(2m\)-cube. Complement the second block of \(m\) coordinate bits. Append the column equal to the sum of the first block minus the sum of the second, which gives zero or one on these rows. The \(2m\) coordinate columns are independent. Every column passes the density test, and the appended column has a unique representation using all \(2m=H^2/2\) coordinates of this basis. The example has only \(2m+1\) columns. [Construction and independence](CubeSliceSharpness.lean) · [Lower bound on layer density](CubeSliceLower.lean)

## Removing easy rows and columns together

On any rectangle, choose a Boolean dictionary of length equal to its ordinary rank for its columns and another for its rows. Delete every row and every column that uses at most \(k\) coefficients in its respective representation. All deleted rows have a cheap protocol on their full row slab, and the same holds for the deleted columns on their full column slab. A surviving label of support size \(s\) at the above threshold necessarily sees fewer than \(2^s/H\) distinct projected profiles.

Suppose that on every rank-greater-than-one rectangle either a direct \(c\)-bit protocol is available or the dictionaries can be chosen so the remaining submatrix has strictly smaller ordinary rank. Write \(b=k(\lceil\log_2(r+1)\rceil+1)+1\). Then the whole matrix has deterministic communication cost at most
\[
 2\Bigl\lceil\log_2\bigl(2\max(r-1,0)+1\bigr)\Bigr\rceil+\max(c,b,2).
\]
Only the central rectangle continues. Each player's input therefore has a publicly determined first stage at which it exits, and the two stage indices select one terminal protocol.

Conversely, failure of this communication bound gives one rectangle of cost greater than \(c\) on which **every** pair of rank-sized Boolean dictionaries leaves a submatrix of the original rectangle's full ordinary rank after all small-support rows and columns are deleted simultaneously. Establishing the existence of suitable dictionaries or a cheap protocol in that case remains open. [Rank descent and converse](LocalCubePeeling.lean) · [Two-message compression](HardCorePeeling.lean)
