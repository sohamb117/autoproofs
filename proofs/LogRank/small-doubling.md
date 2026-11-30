# Deterministic communication with small XOR doubling

Let $M$ be a finite Boolean matrix of real rank $r$. Interpret its distinct rows as vectors over the two-element field and write $A$ for this set. The sumset $A+A$ consists of all pairwise XORs of rows. If $|A+A|\le 2^k|A|$ and $r+1\le 2^\ell$, there is a deterministic protocol of worst-case depth at most $12k+\ell+4$, with the output visible to both parties. The same bound holds when the distinct columns satisfy the doubling hypothesis. In particular, polynomial doubling on either side gives logarithmic communication in $r+1$.

The result applies to matrices with repeated rows or columns. It leaves the general log-rank conjecture open when both doubling constants are large.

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

## Replay with Lean 4.19.0

`XorCoverProtocol.lean` uses the repository's ordinary mathlib environment. The end-to-end theorem in `SmallDoublingProtocol.lean` also imports teorth/pfr at its Lean 4.19.0 revision. From the autoproofs repository root, run the following commands.

```sh
lake exe cache get
lake build proofs.LogRank.XorCoverProtocol
pfr_dir="$(mktemp -d)"
git clone --depth 1 --branch v4.19.0 https://github.com/teorth/pfr.git "$pfr_dir"
test "$(git -C "$pfr_dir" rev-parse HEAD)" = 859f6b23d5532de385cff18fc25381e715dba199
(cd "$pfr_dir" && lake exe cache get && lake build PFR.ImprovedPFR)
export LEAN_PATH="$pfr_dir/.lake/build/lib/lean:$pfr_dir/.lake/packages/LeanAPAP/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
lake env lean proofs/LogRank/SmallDoublingProtocol.lean
```

The public theorems are `LogRank.XorCoverProtocol.small_doubling_protocol` and `LogRank.XorCoverProtocol.either_side_protocol`. The intermediate `weighted_coset_protocol` accepts any explicit cover satisfying its cardinality bound and can be checked without PFR.
