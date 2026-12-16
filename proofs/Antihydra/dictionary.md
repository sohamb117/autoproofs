# Grouping Antihydra digits and escaping a low-degree exceptional set

Here is an unconditional implication about a hypothetical first failure of the orbit of 8. All logarithms are base two. For a list of positive integers $A_1,\ldots,A_q$ and $-H=-\sum A_i$, divide all coordinates by their gcd. Denote the resulting height by $H_*$ and the radical of the product of the resulting coordinates by $R_*$. Define
$$
 B(q)=q!/4^q.
$$

**Claim.** If the first failure is at $n\ge10^6$, there is a single integer $q\le1.502n/\log n$ such that for **every** nonzero homogeneous polynomial $P$ in $q$ variables of degree at most $\lfloor q/1000\rfloor$, there is a grouping and permutation of the positive summands of that prefix with
$$
 P(A_1,\ldots,A_q)\ne0,\qquad H_*>2^{0.0008n}B(q) R_*^{1.01}. \tag{1}
$$
The polynomial may have arbitrary coefficients in characteristic zero. Grouping means keeping the seed term separate and combining consecutive even-position terms into sums. The negative term stays last. All the lists are nondegenerate since all the other terms are positive.

This gives a sufficient quantitative version of higher abc on a restricted family. For each $q$, it would suffice to exhibit one such $P$ and prove $H_*\le B(q) R_*^{1.01}$ off its zeros for grouped and permuted seed-8 prefixes with $n\ge10^6$ and $q\le1.502n/\log n$. One can further restrict the list of groupings to those constructed below. The [reported sharp higher abc statement, lines 378–392](https://math.mit.edu/~drew/abc/index.html) gives neither required numerical bound. This implication is not a proof of that strengthening. The unrestricted analogue is false, as shown below.

## Why permutations help

Take any fixed positive summands together with $2d+1$ positive pieces. Combine the latter into $d+1$ nonempty consecutive groups in every possible way. Permute all $q$ resulting summands. No nonzero homogeneous polynomial of degree at most $d$ vanishes on all these lists.

Indeed, fix the slots for the moving groups and fix the other entries. In cumulative coordinates the $d$ cuts select an increasing $d$-tuple of the $2d$ distinct partial sums. More generally on increasing $r$-tuples from $M$ distinct ordered nodes, a polynomial of degree at most $M-r$ vanishing everywhere is zero. Induct on $M$, the cases $r=0$ or $M=r$ being immediate. Set the last variable to the last node. By induction this restriction vanishes identically, so divide out that linear factor. The quotient vanishes on all tuples from the first $M-1$ nodes and has degree at most $M-1-r$. Apply induction again. Hence our polynomial vanishes on the entire affine plane where the moving entries have fixed sum.

On the common hyperplane $\sum A_i=H$, eliminate $A_q$ and take the highest nonzero homogeneous part of the restriction. The restriction cannot vanish identically by homogeneity and $H\ne0$. A constant nonzero restriction is already impossible. For degree $e\le d$, every monomial of that highest part uses at most $d$ variables. Put those slots and slot $q$ among the moving entries. The restriction to this plane has zero top part, so the coefficient of that monomial is zero. This contradiction proves the assertion. Common rescaling never affects the zero test.

## Construction

Let $l=\log n$, $b=\log 3$, $a=b-1$, $h=a+1/3<.9183$. The binary digits $w_i$ mark even inputs of $x\mapsto\lfloor3x/2\rfloor$, equivalently odd inputs of the shifted map on $x-1$. At first failure there are $(n-1)/3$ ones. If $J$ is their final position, the [positive identity](higher_runs.md) is
$$
 7\cdot3^{J+1}+\sum_{w_i=1}2^i3^{J-i}=2^n v=H,\qquad 1\le v<8(3/2)^n .
$$
The last group has a unique term prime to 3. The separate seed term therefore bounds the gcd by 7.

Use $d=\lfloor n/(500l)\rfloor$. Reserve the first $2d+1$ ones for the moving pieces. They fit in the first $6d+3$ positions by survival through that time. A group starting at $s$ and ending at $t$ contributes, beyond factors 2 and 3, only the integer
$$
 C=\sum_{i=s}^t w_i2^{i-s}3^{t-i}<3^{t-s+1}.
$$
Thus the moving groups together cost at most $b(6d+3)$ bits of log radical, since their spans are disjoint.

On the remaining ones start each group at its first one and include as many successive ones as possible while the cost of the span is strictly below $L$. A word of length $i$ with $k$ ones costs $ai+k$, its negative log probability for the Bernoulli law with probability $1/3$ of a one. This is exactly the [critical tilt](stopped.md). From a group start up to but excluding the next group start the cost is at least $L-b$. The complete word costs less than $.9183 n$. The reserved prefix costs at least $2d+1>2L$ for the choices below ($L\le l+1$, $n\ge10^6$). With $q_0$ equal to two plus the number of remaining groups, this gives
$$
 q=q_0+d,\qquad q_0\le .9183n/(L-1.585)+1.
$$

Each distinct remaining group word contributes its coefficient to the radical at most once. Singletons contribute 1. Hence the log radical is at most
$$
 \log(42v)+b(6d+3)+S(L),\qquad
 S(L)=\sum_{i\ge2,\ 2\le k\le i,\ ai+k<L} bi\binom{i-2}{k-2}.
$$
It follows that
$$
 \log H_*-1.01\log R_*\ge .994n-7-1.01 S(L)-1.01b(6d+3).
$$
Here $(1-.01a)-.994>.00015$ absorbs the fixed gcd loss and rounding at these lengths.

## Numerical estimates

We choose $L$ so that $q_0\le1.5 n/l$ and
$$
 .994n-7-1.01 S(L)-\log B(q_0)>.004n. \tag{2}
$$
For $10^6\le n\le 2^{100}$ the [integer certificate](check_dictionary.py) checks 3,580 consecutive intervals $[N,U]$, $U=N+\lfloor N/64\rfloor$. It upper bounds $S$ by using $.5849$ for $a$ and $1.585$ for $b$. It suffices to enumerate $i\le172$ since $L\le100$. The sum includes every cost strictly below the chosen threshold. By integrating $\log t$,
$$
 \log B(q_0)\le q_0(\log q_0-3.44)+\log q_0+2.
$$
Use the upper bound for $q_0$ at $U$ for the logs, and the bound for $q_0/n$ at $N$ for the coefficient after dividing by $n$. The upper log bound used in the coefficient exceeds 3.44. All comparisons use integers. The minimum certified slack on the left of (2) divided by $n$ exceeds .00427.

For $l\ge100$ use $L=l-2\log l$. The number of words beginning and ending with one of cost below $L$ is at most $2^L/2$. Indeed, on each infinite Bernoulli sequence starting with one, sum $2^{\text{cost}}$ over the eligible prefixes. Successive weights grow at least threefold, so the sum is at most $1.5\cdot 2^L$. Taking expectation counts each word once, and the starting event has probability $1/3$. Consequently $S(L)\le1.355 n/l$ since $i<L/a$. We have $q_0/n\le .919/(L-1.585)\le1.2/l$, so $\log q_0\le l-\log l+.3$. It suffices to check
$$
 (.990-1.4/l)(l-2\log l-1.585)>.919(l-\log l-3.14).
$$
The spare $.031 n/l$ more than covers $9+\log q_0$. The difference is positive at 100 and its derivative exceeds $.05$ thereafter by differentiation.

Finally $\log B(q)-\log B(q_0)\le d l$. Since $l>19$, the extra cost $dl+1.01b(6d+3)$ is less than $.0031 n$. Also $q/1000\le n/(500 l)$. Thus (1) follows from (2) and the permutation argument. The check of [the first million prefixes](check.py) is separate.

## Why the restriction matters

Even this degree allowance cannot make a universal factorial estimate true. For large $m$, take $A=m^4$ and expand $(1+A)^m$. Set $d=\lfloor m/500\rfloor$. Use the first $2d+1$ binomial terms as moving pieces, retaining all later terms individually. Now $q=m+1-d$ and $\lfloor q/1000\rfloor\le d$. Every grouping has gcd 1 since the last term $A^m$ and the sum are coprime. The untouched terms and the sum cost at most $\log(A(A+1))+m\log m$ in log radical. For a group of indices $s$ through $t$ divide by $A^s$. The remaining integer is at most
$$
 (2d+1) m^{2d} A^{t-s}.
$$
This crude estimate alone is insufficient. Instead factor the rational binomial ratios relative to $\binom ms$. With $j=t-s$ clear the common denominator $(s+1)\cdots(s+j)$. Each term in the resulting numerator is at most $m^j A^j$, and all prime factors of the removed binomial and denominator are at most $m$. Thus the additional log radical is at most $\sum(\log(j+1)+5j\log m)\le d+5d\log m$. The log height is at least $4m\log m$, whereas $\log B(q)+1.01\log R_*$ is at most $(2.03+o(1))m\log m$. Permutations and cuts escape every polynomial of the proposed degree. A successful proof must use further arithmetic of the powers of 2 and 3 or the particular seed.

## Asymptotic tradeoff

For an unbounded family of first-failure words with the same height, gcd, and digit conditions, replace $d$ by $\lfloor\rho n/l\rfloor$ for fixed $\rho>0$ and take $L=l-2\log l$. (The seed 8 itself has at most one first failure, so this is uniform size analysis, not a claim of infinitely many failures.) Then
$$
 q\le(h+\rho+o(1))n/l,\qquad
 \log(H_*/R_*^{1.01})\ge(1-.01a-o(1))n.
$$
All the grouped lists escape any one prescribed exceptional polynomial in the sense that at least one list escapes it whenever its degree is at most $d$. Thus for exceptional degree $\gamma q$ and log constant $\lambda q\log q$, a strict asymptotic budget is
$$
 \gamma < \rho/(h+\rho),\qquad
 \lambda < (1-.01a)/(h+\rho).
$$
Equivalently one may choose a positive $\rho$ if $0\le\gamma<1$ and $\lambda h<(1-.01a)(1-\gamma)$. With factorial growth ($\lambda=1$), this allows any $\gamma<1-h/(1-.01a)$, approximately 0.0763. This does not supply a numerical cutoff at the improved rates.

[Small-case checks](check_cuts.py) use full column rank modulo 1000003 to test interpolation in degrees 1 through 4, and verify 6,370 grouped integer identities for the actual orbit. The numerical inequalities and interpolation lemma have separate proofs above.

[Paired changes of existing boundaries](toggles.md) improve the degree allowance without adding moving groups.
