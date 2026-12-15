# XOR growth after a one-sided restriction

A symmetric Boolean lookup matrix can have logarithmic deterministic communication even when a large selection of its rows defeats every scale in the XOR-sumset upper bound. This persists when the bound uses the true real rank of the selected rows.

Fix an integer $m\ge0$ and put
$$
 h=2^m,\qquad u=(m+1)h,\qquad N=2^{8u},\qquad d=16hu.
$$

There are $N$ word labels and at most $d$ coordinate labels on each side. A word paired with a coordinate returns the indicated bit of that word. Every other pair returns zero. Writing $q$ for the actual number of coordinates, the rank is exactly $r=2q$ over every field. The matrix is the sum of $2q$ positive rectangles; allowing negative rectangles cannot shorten the decomposition.

## The obstruction

Choose any set $A$ of at least $2^{7u}=N^{7/8}$ distinct row profiles, keeping all the original columns. Write $r_A$ for the real rank of the resulting Boolean matrix, and let $S_t=t(A\cup\{0\})$ consist of the XOR sums of at most $t$ selected rows. For all positive $t$ satisfying $2t\le h$,
$$
 |S_t+S_t|\ge 2^{ut}|S_t|.
$$

At later scales the term $t\ell$ already incurs a large cost. For every $t\ge1$ and every choice of $k,\ell$ satisfying $|S_t+S_t|\le2^k|S_t|$ and $r_A+1\le2^\ell$, the previously proved numerical estimate $B=12k+t\ell+4$ satisfies
$$
 (m+1)(2d)\le 128B^2,\qquad r\le 2d.
$$

Taking $m\ge128c^2$ gives $B>c\sqrt r$ for any prescribed nonnegative integer $c$. Covering the full row set by at most $2^u=N^{1/8}$ cells leaves at least one cell above the selection threshold, even if cells overlap. Every such cell has an actual public-output protocol of depth at most $2\ell+2$. Symmetry gives the same statements on column selections that keep all the original rows. The theorem measures the doubling estimate on the side selected by the cover.

## Why arbitrary large selections still grow

The words come from the $2h$ power moments of elements of $\mathbb F_{2^{8u}}$. If two sets of at most $h$ field elements have the same moment sum, interpolation on their union isolates the coefficient at each point. Thus the sets agree. Expressing the field elements in a binary basis gives words with at most $2h(8u)=d$ coordinates. We choose a basis from the word rows and express every word in that basis. This preserves every equality of XOR sums and makes every coordinate unit vector an actual word. The resulting identity submatrix forces the exact field rank. The power-moment independence argument is classical. [Coding-theory background](https://www.math.toronto.edu/swastik/courses/rutgers/codes-S16/lec5.pdf)

Only the coordinate labels can contribute profiles outside the word family. In a large selection enough codewords remain to put $2^{6u}$ candidates in each of $2t$ disjoint groups. Picking one from each group produces a distinct sum. In the other direction, an ordered list of $t$ elements from $A\cup\{0\}$ specifies an element of $S_t$. Comparing these counts gives the growth inequality.

## Switching sides after one bit

Alice can announce whether she holds a word or a coordinate. In a word cell, there are at most $|Q|+1$ distinct column profiles, where $Q$ is the coordinate set. In a coordinate cell, there are at most $|Q|$ distinct row profiles. The party holding a coordinate can send it to the party holding a word to identify the output.

More generally, suppose Alice can announce her cell in $a$ bits. Each occupied cell may independently choose its row or column set. If the chosen set has XOR doubling at most $2^k$ and the cell's real rank plus one is at most $2^\ell$, a public deterministic protocol has worst-case depth at most $a+12k+\ell+4$. These statements leave simultaneous two-sided restrictions available for the general log-rank problem.

## Replay

The construction, cardinality bounds, and communication barrier use the ordinary Lean 4.19.0 project environment.

```sh
lake exe cache get
lake build proofs.LogRank.HereditaryLookupBarrier proofs.LogRank.LookupTypeCut
```

The main endpoints are `LogRank.HereditaryLookupBarrier.fixed_side_cover_barrier` and `LogRank.HereditaryLookupBarrier.cheap_on_every_large_cell`. The positive protocol theorem `LogRank.XorCoverProtocol.adaptive_cell_protocol` also uses the pinned polynomial Freiman–Ruzsa dependency. After setting up its environment, run the following checks from the repository root. [PFR setup instructions](small-doubling.md)

```sh
lake build proofs.LogRank.XorSumsetDimension proofs.LogRank.XorSumsetRank
lake env lean -o .lake/build/lib/lean/proofs/LogRank/SmallDoublingProtocol.olean proofs/LogRank/SmallDoublingProtocol.lean
lake env lean proofs/LogRank/AdaptiveCellProtocol.lean
```
