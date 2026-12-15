# Dense corners with a change of characteristic

The [rank-history bound](prime-rank-history.md) sharpens the density exponent and the interactive protocol below.

Let $M$ be a finite binary matrix, $r$ its real rank, and $d=\lceil\log_2(r+1)\rceil$. Fix integers $q\ge1$ and $a,w\ge0$. Suppose that every rectangular restriction $N$ satisfies one of the following conditions.

* Some prime $p$ gives $\mathrm{rank}_p N\le w$.
* There is a Cartesian submatrix $C$ occupying at least $2^{-a}$ of the entries of $N$, and a prime $p$ such that $q\,\mathrm{rank}_p C\le(q-1)\mathrm{rank}_p N$.

The prime may be chosen afresh at every restriction. Then $M$ has a deterministic public-output protocol of polylogarithmic depth whenever $a,q,w$ are polylogarithmic in $r+1$. The following two explicit bounds hold. Set $g=2q$, $B=2gd$, $h=a+d+1$, and $A=a q(2qd^2+1)+w+1$.

$$D(M)\le (2h)g(Bd+1)(2g)(d+1)+w+1,$$

$$D(M)\le 8q(d+1)(A+d+1)+2.$$

The first protocol operates directly with prime ranks. The second takes a chain of modular corners before communicating. For fixed density, fractional loss and stopping rank, the second bound is $O((1+d)^3)$. Both bounds hold for arbitrary matrix dimensions and allow duplicate inputs. [Direct protocol](DensePrimeProtocol.lean) · [Protocol through real-rank descent](DensePrimeRealProtocol.lean)

The corner may also be specified over any field, including a field of characteristic zero or an extension of a prime field. The family of available fields can be infinite. For an integer parent and corner, there is a prime attaining the parent's rank over the witness field while the corner's rank stays at most its rank over that field. [Characteristic transfer](DenseCharacteristicTransfer.lean)

Nisan and Wigderson's real-rank density criterion gives polylogarithmic communication from a hereditary dense **real** rank drop. The result here permits a modular certificate even on corners retaining full real rank. We also prove a quantitative conversion back to a dense real-rank drop. [Nisan and Wigderson, *On Rank vs. Communication Complexity*](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/NOAM/RANK/journal.pdf) · [Lokam, *Complexity Lower Bounds Using Linear Algebra*, §5.1](https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/lokam-book.pdf)

## Why changing primes has bounded cost

For a binary integer matrix $N$ of real rank $s\le2^d$, every finite set $E$ of primes satisfies

$$\sum_{p\in E}\lfloor\log_2p\rfloor\bigl(s-\mathrm{rank}_p N\bigr)\le ds.$$

Choose a nonsingular $s$-by-$s$ integer minor $U$. Reduction mod $p$ maps its integral cokernel onto its modular cokernel. Thus $p^{s-\mathrm{rank}_p U}$ divides $|\det U|$. Different primes contribute coprime factors, while $|\det U|\le s!\le 2^{ds}$. The modular rank of the minor is at most that of $N$. In particular, no more than $2gd$ primes can each lose at least $s/(2g)$ dimensions on the same matrix. [Integral divisibility](ModularRankDeficit.lean) · [Weighted determinant bound](DensePrimePacking.lean)

In the direct protocol, consider a range where the initial real rank is at most $R$ and the current real rank is greater than $(1-1/(2g))R$. A successful modular step reduces the selected prime's rank below $(1-1/g)R$. This deficit persists under restriction, so at most $B$ distinct primes can have succeeded while the real rank stays in that range. For a set $E$ of primes used so far, the budget

$$\max(1,R)^{B-|E|}\prod_{p\in E}\mathrm{rank}_p N$$

decreases by a factor at most $(g-1)/g$ at a successful step. A new prime uses one of the unassigned factors. This argument works for an unrestricted collection of eligible primes. [Rank intervals and their budgets](DenseRankWindows.lean)

To exploit a dense corner, apply the row-space projection inequality

$$\mathrm{rank}_p N[L,*]+\mathrm{rank}_p N[*,S]\le \mathrm{rank}_p N+\mathrm{rank}_p N[L,S].$$

At least one of the two full slabs has the needed rank drop. Its row or column label set occupies at least the corner density on that side. The players can precompute the sequence of trials that would follow if every trial missed. Each sends the first index at which their input would match. The earlier index determines the next subproblem. Each block of $2^a$ misses halves the remaining input volume. Removing duplicate row and column profiles bounds the starting volume by $2^{2r}$. [Slab conversion](DenseFieldCorners.lean) · [Compressed peeling](DensePeelProtocol.lean) · [Density schedule](DensePeelSchedule.lean) · [Input representatives](DenseRankRepresentatives.lean)

For the geometric conversion, follow just the dense corners while the real rank stays above $(1-1/(2q))R$. Each nested corner multiplies the reciprocal density by at most $2^a$. The same determinant bound limits the number of primes and the number of times each can be used. A terminal rectangle of modular rank at most $w$ has a deterministic protocol of depth $w+1$, hence a monochromatic subrectangle of relative area at least $2^{-(w+1)}$. Altogether, every starting restriction of real rank $R\ge2$ contains a subrectangle of relative area at least $2^{-A}$ and real rank at most $(1-1/(2q))R$. [Geometric descent](DensePrimeDescent.lean)

If a designated corner retains more than $(1-1/(2q))$ of its parent's real rank, all primes that certify the stipulated loss on it obey $\sum_p\lfloor\log_2p\rfloor\le2qd$. Thus every relevant prime on such a corner is smaller than $2^{2qd+1}$. This gives a finite range for a search for modular witnesses. The endpoint is `certificate_weight`. [Prime certificate bound](DensePrimeProtocol.lean)

## A corner that singles out any prescribed prime

For a prime $p$, take $U=(J_{p+1}-I_{p+1})^{\otimes p}$, and stack it above an identity matrix of the same order. The full binary matrix has rank $(p+1)^p$ over every field. Its upper half has the same real rank. In characteristic $p$ it has rank $p^p\le (p+1)^p/2$, and in every other prime characteristic it has full rank. Every predetermined finite list of primes therefore misses the drop on some designated half-density slab. This establishes a statement about those slabs. The example itself has a short protocol since its number of columns equals its rank. [Construction and rank proof](DenseArbitraryPrimeWitness.lean)

A second example has complementary half-density slabs in a rank-$4n$ parent. Both retain real rank $4n$. One loses $n$ dimensions over $\mathbb F_2$, and the other loses $n$ over $\mathbb F_3$. [Complementary slabs](DenseFieldDropWitness.lean)

## Remaining problem

The proofs convert a supplied hereditary density property into a protocol. They leave open whether every binary matrix of real rank $r$ has the required dense modular corner or a low-rank terminal with polylogarithmic parameters. The designated-slab examples identify a difference between real and modular certificates at a fixed position.
