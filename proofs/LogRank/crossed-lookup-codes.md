# Crossed lookup separates small profile sets from cheap communication slabs

Alice has an address \(i\in[n]\) and a Boolean word \(u\in\{0,1\}^n\). Bob has a word \(v\) and an address \(j\). They publicly compute \(v_i\mathbin{\mathrm{XOR}}u_j\). Every original row and column is a different complete profile. For \(n=2^d\), the exact deterministic communication cost is \(2d+2\). The same exact cost survives deletion of any **fewer than \(2^{n-1}\) rows and fewer than \(2^{n-1}\) columns simultaneously**. [Distinct profiles](CrossedLookupEscape.lean) · [Exact full cost](CrossedExactProtocol.lean) · [Exact cost after arbitrary deletions](CrossedDeletionCost.lean)

There is nevertheless an inexpensive structured removal. For fixed \(i_0\), the row slab \(i=i_0\) costs at most \(d+2\) on all columns. Bob sends \(j\) and \(v_{i_0}\), then Alice announces their answer. Removing this slab lowers the ordinary real rank of the Boolean matrix for \(n\ge3\). The slab contains \(2^n\) distinct rows and is precisely the set where two actual columns disagree. Thus the difference between counting removed profiles and bounding the protocol on their whole slab already matters on this explicit matrix. [Address slab and rank loss](CrossedLookupEscape.lean)

## A positive criterion using the same query

Let a Boolean matrix have ordinary real rank \(r\). On each restriction of ordinary sign-table rank greater than one, suppose it admits a direct \(b\)-bit protocol or has two actual rows or columns whose agreement and disagreement parts are both nonempty, with a \(b\)-bit protocol on one part. It then has a deterministic protocol of cost at most
\[
 2\lceil\log_2(r+1)\rceil+\max(b,3).
\]
Both answers to an informative comparison decrease sign-table rank, since one answer makes the compared sign rows equal and the other makes them negatives. Only the outcome with no supplied terminal continues. The two players can name their first exit stages from that public sequence with logarithmic overhead. Conversely, violating this cost bound forces a rectangle on which every informative physical comparison has two outcomes of cost greater than \(b\), whichever player sends the comparison bit. Establishing that a cheap outcome or another efficient interaction always exists remains open. [General disagreement protocol](OneSidedDisagreement.lean)

## Both product codes

Let \(S\) be the sign table of crossed lookup, and let \(R_j(S)\) denote the rank of its \(j\)-fold row products. It has ordinary real rank \(n^2\). For every \(n,j\ge1\),
\[
 R_j(S)=R_j(S^\top)=n\sum_{\substack{k\le j\\k\equiv j\pmod 2}}\binom nk.
\]
The first factor of the lookup tensor contributes the independent square-free parity characters of the indicated degrees. Repeating a coordinate twice leaves the sign product unchanged. The transposed lookup factor has rank \(n\) at every positive degree. Consequently, when \(n\ge(K+1)(L+1)\), both product-rank sequences grow strictly faster than a factor \(K\) in every step \(j\to j+1\) for \(1\le j\le L\). [All-degree ranks and growth](CrossedHigherRanks.lean)

Every nonzero vector in either degree-\(j\) product space is nonzero on at least \(2^{n-j}\) profiles for \(j\le n\). Fixing an address at which the vector is nonzero leaves a nonzero polynomial of degree at most \(j\) on the opposite Boolean word. An induction on variables and degree bounds its support. The ordinary spans of both output-indicator matrices obey the analogous degree-one bound. [Cube polynomial distance](CubePolynomialDistance.lean) · [Restriction to a fixed address](CrossedDistance.lean)

All degree-\(j\) ranks for \(j\le L+1\), in both orientations, retain their exact values under simultaneous deletion of fewer than \(2^{n-(L+1)}\) rows and as many columns for \(L+1\le n\). If the retained rows span the original row space on all columns, the same equality holds after restricting columns, and all row-product spaces restrict identically. The minimum distance on the other side then preserves the product rank. [General rank-preservation lemma](ProductRankDeletion.lean) · [Simultaneous two-sided stability](CrossedDeletionBarrier.lean)

Both Boolean output indicators have ordinary real and rational rank \(n^2+1\). More generally, a sign table with a pair of opposite rows and a pair of opposite columns gains exactly one ordinary rank in either binary indicator in characteristic zero. For crossed lookup these ranks persist below the degree-one deletion threshold. Their sum lower-bounds the number of leaves of a public-output protocol; at \(n=2^d\), depth \(2d+1\) has only \(2n^2\) leaves. The matching protocol sends the two addresses and two bits. [Opposite pairs](ComplementaryRanks.lean) · [Counting both output colors](CrossedExactProtocol.lean)

The [persistent-rectangle theorem](persistent-moment-cores.md) concerns all removals whose discarded slabs have small communication cost. Crossed lookup shows why large two-sided product growth, large distance, and stability under small *numbers* of profile deletions do not by themselves resolve the surviving case.
