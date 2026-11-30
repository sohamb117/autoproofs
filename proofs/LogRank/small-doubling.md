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

## Replay with Lean 4.19.0

`XorCoverProtocol.lean` uses the repository's ordinary mathlib environment. The end-to-end theorem in `SmallDoublingProtocol.lean` also imports teorth/pfr at its Lean 4.19.0 revision. From the autoproofs repository root, run the following commands.

```sh
lake exe cache get
lake build proofs.LogRank.XorSumsetDimension proofs.LogRank.XorSumsetRank
pfr_dir="$(mktemp -d)"
git clone --depth 1 --branch v4.19.0 https://github.com/teorth/pfr.git "$pfr_dir"
test "$(git -C "$pfr_dir" rev-parse HEAD)" = 859f6b23d5532de385cff18fc25381e715dba199
(cd "$pfr_dir" && lake exe cache get && lake build PFR.ImprovedPFR)
export LEAN_PATH="$pfr_dir/.lake/build/lib/lean:$pfr_dir/.lake/packages/LeanAPAP/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
lake env lean proofs/LogRank/SmallDoublingProtocol.lean
```

The public theorems in `LogRank.XorCoverProtocol` include `small_doubling_protocol`, `either_side_protocol`, `sumset_protocol`, `mixed_rank_protocol`, and `rank_ratio_protocol`. The intermediate `weighted_coset_protocol` accepts any explicit cover satisfying its cardinality bound and can be checked without PFR.
