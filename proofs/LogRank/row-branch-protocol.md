# Deterministic communication from a branch decomposition of one player's inputs

Let $M$ be a finite binary matrix. Fix a binary tree covering its row labels, a nonempty list of fields $K_1,\ldots,K_k$, and a nonnegative integer $w$. At every tree edge, let $S$ be the row labels on one side. Suppose that for some field in the list the spans of $S$ and its complement intersect in dimension at most $w$. The choice of field may depend on the edge. These spans use all original columns.

Write $r_i=\operatorname{rank}_{K_i}M$ and $m=\prod_i\max(0,r_i-w)$. Then the number of distinct rows satisfies

$$N_{\rm rows}(M)\le \max(1,2m-1)\,2^{w+1}.$$

In particular, for a single field the bound grows linearly with rank at fixed $w$. If $r_i\le w+2^{d_i}$, the players compute every entry with at most

$$D(M)\le \sum_i d_i+w+3$$

bits. Alice sends the index of her row profile and Bob announces the answer. The same theorem applies with the players reversed. Neither crossing ranks nor VC dimensions occur in the hypotheses. The formal endpoints are `profiles_exact`, `profiles` and `protocol`. [RowBranchProtocol.lean](RowBranchProtocol.lean)

## Why the number of terminal regions is linear

For a set $P$ of current rows, use the integer potential $\mu(P)=\prod_i(\operatorname{rank}_{K_i}(M[P,*])-w)_+$. On each edge, its certifying field bounds the sum of the two child factors by the parent factor, and every other factor decreases under restriction. The sum of both child potentials therefore stays at most the parent potential. If $\mu(P)\le1$, some field gives local rank at most $w+1$. A basis of columns then distinguishes all local profiles with at most $w+1$ bits.

For $\mu(P)>1$, a centroid partitions the row set into three regions. Each child has at most half the parent potential. The sum of all three child potentials is at most $\mu(P)$, because this partition can be obtained by two successive cuts from the original tree. Give a region with potential $t$ an allowance $g(t)=\max(1,2t-1)$. If $\mu(P)>1$, the sum of the three child allowances stays at most $g(\mu(P))$. This also counts nonempty regions where one field's excess rank vanishes. Thus at most $g(m)$ terminal regions are needed. [RankCentroid.lean](RankCentroid.lean) · [RowBranchProtocol.lean](RowBranchProtocol.lean)

## Choosing the player after an announcement

Alice may first send $a$ bits specifying a row class, after which Bob sends $b$ bits specifying a conditional column class. On each resulting nonempty rectangle either player's inputs can have the branch decomposition above, with a separate tree for every cell. If $r=\operatorname{rank}_{\mathbb R}M\le w+2^d$, then the total cost is at most $a+b+kd+w+3$. The rank condition is on the original matrix. [AdaptiveRowBranch.lean](AdaptiveRowBranch.lean)

The symmetric lookup example has rank $2n$ in every field and at least $2^n$ distinct profiles on each side. For a single field, every row-only or column-only tree satisfying the condition must obey $n\le w+d+2$ when $2n\le2^d$. For a list of $k$ fields the bound is $n\le w+kd+2$. Yet the matrix has an interactive protocol of cost at most $\lceil\log_2(n+1)\rceil+2$. The inputs are either Boolean words or coordinate indices. After each player announces that type, the two same-type blocks vanish, and each mixed block has independent coordinate inputs. Each resulting block therefore has width zero on an appropriate side. [RowBranchWitness.lean](RowBranchWitness.lean)

## Open step

The counting bound is a sufficient condition for short deterministic communication. The lookup example rules out a universal small-width tree on one fixed player's labels. A possible next step is to exhibit, for general binary matrices of rank $r$, short initial messages that leave cells with a small-width tree on either side, or to identify an algebraic certificate for interaction in the remaining cells.
