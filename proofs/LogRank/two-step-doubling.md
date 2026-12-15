# Choosing the first speaker and the local side

For every integer $m\ge6$, there is a symmetric Boolean matrix $H_m$ with a public deterministic protocol of depth at most $34+14m$. Write $n=2^m$. Its rank $r$ over any field is at most $2^{22}n^{10}$.

Either player may send an initial message with at most $2^n$ possible values. Even an overlapping cover by that many sets leaves one cell with the following properties.

* Its real rank $r_C$ is at least $8n$.
* Choose either the rows or the columns of the conditioned matrix, and let $P$ be the set of distinct binary profiles on that side. For every positive integer $t$ with $2t\le n$, the padded XOR sumset $S_t=t(P\cup\{0\})$ satisfies $|S_t+S_t|\ge2^{nt}|S_t|$.
* At any positive integer scale $t$, if $|S_t+S_t|\le 2^k|S_t|$ and $r_C+1\le2^\ell$, the small-doubling protocol's numerical budget $B=12k+t\ell+4$ obeys $2B\ge n$. In particular, $r\le2^{32}B^{10}$ for the full real rank $r$.
* The actual deterministic communication on the same cell is at most $34+14\ell$ bits.

Thus all choices of initial speaker, initial one-sided message of at most $n$ bits, local orientation, and sumset scale still leave a polynomial loss for this certificate on a logarithmic-communication family. The unrestricted Lovász–Saks conjecture remains open. The result concerns the numerical small-doubling bound; the example itself admits a cheap interactive protocol.

## The lookup protocol

In the underlying rectangular matrix $M$, Alice holds a codeword index $i$ and an address table $f:J\to Q$. Bob holds either a coordinate $s\in R$ or a pair $(j,v)$ consisting of a query and a second codeword index. In the first case the answer is $a_i(s)$. In the second it is $b_v(f(j))$. Bob first tells Alice which coordinate or query he has. Alice can announce the first answer directly. In the second case she sends the address $f(j)$, and Bob announces the bit. The depth is at most $15+7m$ and the factorization width is at most $2^{10+5m}$.

Pad $M$ with a zero row and a zero column to obtain $D$. Both players in the symmetric matrix hold pairs of padded labels. Its entry on $(x,s),(x',s')$ is $D(x,s')\mathbin{\mathrm{XOR}}D(x',s)$. Evaluating the two terms gives the stated protocol. Over any field, the rank grows from $r_0$ to at most $r_0^2+2r_0$, by the polynomial identity for the XOR of two bits.

## Why both orientations expand on the same cell

Restrict a cover to the distinguished inputs $(x,\bot)$, where $\bot$ selects the padded zero column. One cell contains at least a $2^{-n}$ fraction of this fiber. It has many values of Alice's first codeword index. It also realizes every address at some query $j$. Indeed, if all queries miss an address then the fraction of surviving tables is at most $((|Q|-1)/|Q|)^{|J|}<2^{-n}$ for $|J|=n|Q|$. The two independent short-sum codes now force growth among the rows and among the columns of the distinguished fiber.

The cell can include many inputs outside that fiber. For the columns of the entire cell, the profile family is a sum $F+G$ of the two crossed lookup terms. Projection $e$ to the distinguished fiber kills $G$. Choosing one representative for each projected value gives
$$
  |e(2tF)|\,|tG|\le |2t(F+G)|,\qquad
  |t(F+G)|\le |tF|\,|tG|.
$$
The second factor cancels from the ratio. For the rows, projection to the distinguished opposite inputs retains the first code and the total number of labels controls the denominator. Symmetry transfers the entire argument to the other choice of opening speaker.

## One preliminary message versus two

Two preliminary messages handle all cells of this same family. Alice sends the query belonging to her crossed lookup in at most $11+5m$ bits. Bob sends its reply together with his own query in at most $16+7m$ bits. On every resulting rectangle, one possible reply to Bob’s query and one bit determine Alice’s row. There are at most $2(|Q|+3)\le 2^{6+2m}$ distinct rows.

At scale $t=1$, every rectangle consequently admits $k=\ell=7+2m$ in the small-doubling certificate. The complete numerical bound, including both preliminary messages, is $122+38m$. For every $m\ge10$ this is strictly below $2^{m-1}$, the lower bound after any one preliminary message. Direct row encoding after the same two messages gives the public deterministic depth $34+14m$. The distinction concerns how many interactive messages precede the certificate. The evaluation protocols then continue within the selected rectangle.

## Lean verification

The principal results are `either_opener_barrier`, `growth`, `column_opening_is_transpose`, `protocol`, `cheap_on_dense_cell`, `rank_bound`, and `polynomial_loss` in [SymmetricBarrier.lean](SymmetricBarrier.lean). The first-stage density argument is in [AddressCellDensity.lean](AddressCellDensity.lean) and the projection inequality is in [ProductGrowth.lean](ProductGrowth.lean). The positive two-message bounds are `two_message_certificate`, `conditional_protocol`, and `two_message_budget` in [TwoMessageSeparation.lean](TwoMessageSeparation.lean). All use the repository's Lean 4.19 toolchain.

```bash
lake build proofs.LogRank.TwoMessageSeparation
```
