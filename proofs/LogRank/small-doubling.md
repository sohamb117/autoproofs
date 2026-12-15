# Deterministic communication with small XOR doubling

Let $M$ be a finite Boolean matrix of real rank $r$. Interpret its distinct rows as vectors over the two-element field and write $A$ for this set. The sumset $A+A$ consists of all pairwise XORs of rows. If $|A+A|\le 2^k|A|$ and $r+1\le 2^\ell$, there is a deterministic protocol of worst-case depth at most $12k+\ell+4$, with the output visible to both parties. The same bound holds when the distinct columns satisfy the doubling hypothesis. In particular, polynomial doubling on either side gives logarithmic communication in $r+1$.

The protocol handles repeated rows and columns. The unrestricted log-rank conjecture remains open in this investigation.

## Why the messages are short

Choose a subgroup $H$ and a set $C$ of representatives such that $A\subseteq C+H$. Each column restricts to a character on $H$, taking values in $\{+1,-1\}$. Write $B$ for the set of distinct restricted characters. Alice names the coset of her row. Bob identifies the restricted character and sends the bit on the representative. Alice evaluates the character on the difference between her row and the representative and announces the output.

The signed rows lie in a real vector space of dimension at most $r+1$, because a signed row is the all-ones vector minus twice the original row. Distinct characters on $H$ are linearly independent. Select independent rows from their character table, and translate them inside each coset. Translation preserves independence by multiplying each column by a nonzero sign. Every intersection with the input row set therefore contains at most $r+1$ members of the translated basis. Counting over the translations gives
$$
 |A|\,|B| \le |C|\,|H|\,(r+1).
$$
The Lean theorem `cover_spectrum` proves this for any subspace containing the signed rows.

The auxiliary polynomial Freiman–Ruzsa covering theorem of Jyun-Jie Liao, formalized as `PFR_conjecture_improv_aux`, gives a cover satisfying
$$
 |C|^2 |H| \le 2^{12k}|A|.
$$
Combining the inequalities bounds $|C|\,|B|$ by $2^{12k}(r+1)$. The protocol tree accounts explicitly for rounding message lengths, the representative bit, and the public output. [PFR source at the pinned revision](https://github.com/teorth/pfr/blob/859f6b23d5532de385cff18fc25381e715dba199/PFR/ImprovedPFR.lean#L865)

## Short XOR sums and a bound for every matrix

Let $S_t=t(A\cup\{0\})$ be the set of XORs of at most $t$ input rows. For $t\ge1$, if $|S_t+S_t|\le 2^k|S_t|$, the protocol costs at most $12k+t\ell+4$ bits. The sign of an XOR is the pointwise product of the signs of its summands. Products of $t$ basis vectors span a space of dimension at most $(r+1)^t$, and the enlarged row set contains every original row. Two coordinate axes in $\mathbb F_2^n\times\mathbb F_2^n$ illustrate the difference between scales. Their initial doubling ratio exceeds $2^{n-1}$, while their two-fold sumset is the whole group and has doubling ratio one.

Write $q=\operatorname{rank}_{\mathbb F_2}M$. Every $S_t$ lies in the binary row space and thus has at most $2^q$ elements. If $q\le(m+1)k$, one of the dyadic scales $t=2^j$ with $0\le j\le m$ has doubling at most $2^k$. Otherwise, multiplying the growth factors would give more than $2^q$ rows at the next scale. This yields the following worst-case bound for **every** Boolean matrix.
$$
 D(M)\le 12k+2^m\ell+4
 \qquad\text{if } q\le(m+1)k,\quad r+1\le 2^\ell .
$$
In particular, when $4^m\ell\le q$, the verified specialization is
$$
 D(M)\le 13\left(\left\lfloor\frac{q}{m+1}\right\rfloor+1\right)+4 .
$$
These are mixed-rank guarantees. Ben-Sasson, Lovett, and Ron-Zewi previously used approximate duality and PFR for related binary-rank and discrepancy bounds. Sudakov and Tomon proved a general $O(\sqrt r)$ upper bound in the real rank. [Ben-Sasson–Lovett–Ron-Zewi](https://ieee-focs.org/FOCS-2012-Papers/4874a177.pdf) · [Sudakov–Tomon](https://doi.org/10.1007/s10107-024-02117-9)

## A high-doubling family with exact communication cost

Take $b$ blocks and $d$ bit positions per block. In each block, both participants may hold either a $d$-bit word or one of its coordinate indices. The matrix entry is the selected bit when both inputs belong to the same block and contain one word and one index. Every other entry is zero. The matrix is symmetric.

For $b,d>0$, Lean proves
$$
 \operatorname{rank}_F M=2bd\quad\text{for every field }F,
 \qquad D(M)=\lfloor\log_2(bd)\rfloor+3 .
$$

The $2bd$ positive rectangles partition the 1-entries and have optimal length even among signed decompositions. To evaluate an entry, the party holding a coordinate sends its block and position, with a sentinel for an incompatible input. For the matching lower bound, the indicator of output 1 has rank $2bd$. The indicator of output 0 has rank $2bd+1$, because the original matrix has a zero row and a zero column. The two output ranks require at least $4bd+1$ leaves in any public-output protocol. The word inputs alone form an all-zero rectangle containing at least half of the input labels on each side.

The complete row set $A$ nevertheless grows rapidly under XOR, and by symmetry so does the column set. For $1\le t\le b/2$ and any integer $e$ satisfying $b2^e\le 2^d$,
$$
 |S_t+S_t|\ge 2^{et}|S_t|,\qquad S_t=t(A\cup\{0\}).
$$

Each row occupies one block. A sum of $t$ rows can be specified by $t$ block labels and $t$ local row profiles. In the opposite direction, placing independently chosen local rows in $2t$ distinct blocks produces a distinct sum for every choice. These counts give the displayed inequality.

To quantify the loss, set $b=2\cdot 2^m$ and $d=2(m+1)2^m$, and write $r=2bd$. For every scale $t\ge1$ and every admissible pair of input parameters $k,\ell$ for the sumset protocol, its numerical upper estimate $B=12k+t\ell+4$ satisfies
$$
 (m+1)r\le 8B^2 .
$$

Thus, for any fixed nonnegative integer $c$, choosing $m\ge8c^2$ forces every such estimate above $c\sqrt r$, while the exact communication cost stays logarithmic in $r$. This limits what the whole-row or whole-column doubling estimate from this note can certify. The construction leaves open protocols that first restrict the parties' inputs or use another cover.

## Replay with Lean 4.19.0

`XorCoverProtocol.lean` uses the repository's ordinary mathlib environment. The end-to-end theorem in `SmallDoublingProtocol.lean` also imports teorth/pfr at its Lean 4.19.0 revision. From the autoproofs repository root, run the following commands.

```sh
lake exe cache get
lake build proofs.LogRank.BlockOrbitWitness proofs.LogRank.XorSumsetDimension proofs.LogRank.XorSumsetRank
pfr_dir="$(mktemp -d)"
git clone --depth 1 --branch v4.19.0 https://github.com/teorth/pfr.git "$pfr_dir"
test "$(git -C "$pfr_dir" rev-parse HEAD)" = 859f6b23d5532de385cff18fc25381e715dba199
(cd "$pfr_dir" && lake exe cache get && lake build PFR.ImprovedPFR)
export LEAN_PATH="$pfr_dir/.lake/build/lib/lean:$pfr_dir/.lake/packages/LeanAPAP/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
lake env lean proofs/LogRank/SmallDoublingProtocol.lean
```

The public theorems in `LogRank.XorCoverProtocol` include `small_doubling_protocol`, `either_side_protocol`, `sumset_protocol`, `mixed_rank_protocol`, and `rank_ratio_protocol`. The intermediate `weighted_coset_protocol` accepts any explicit cover satisfying its cardinality bound and can be checked without PFR.

The high-doubling construction uses the ordinary project environment. Its main endpoints are `LogRank.BlockIndex.exact_protocol_cost` and `LogRank.BlockIndex.arbitrary_constant_loss` in `BlockOrbitWitness.lean`.
