# Merging occupied intervals in the Antihydra separation bound

For every fixed pair of distinct nonnegative integers $x>y$ write $H(x)=\lfloor 3x/2\rfloor$ and let $D_N(x,y)$ count positions $0\le i<N$ where $H^i(x)$ and $H^i(y)$ have opposite parity. I obtain
$$
 \liminf_{N\to\infty}\frac{D_N(x,y)}{\ln N\ln\ln N}
 \ \ge\ \frac1{3.64\ln(1.869)}>0.439.
$$
This improves the constant in [the separation argument](distance.md). The application to $x=8,y=1$ counts exactly $E_N(7)$, since $H(1)=1$ and $H^i(8)=T^i(7)+1$ for $T(d)=\lceil 3d/2\rceil$. The argument is asymptotic and does not give a positive density.

## A bound for one cover

Set $a=2/3$, $b=\log_2 3<1.585$, and $A=.585/.869$. Take integer lengths $T_j$ growing by factors at least 1.5. Call a length sparse at level $K\ge1$ if some integers $u>v\ge0$ satisfy
$$
 3(u-v)\le 2^{A T_j},\qquad D_{T_j}(u,v)\le K.
$$
I claim the number of such lengths is $O(\exp(3.64K))$. Choose just one witnessing pair per sparse length.

Partition $[0,1)$ into $5K$ equal half-open bins and mark the bins containing a disagreement time divided by $T=T_j$. There are at most $K$ marked bins and at least one, since otherwise $2^T$ divides $u-v$. A cover contains all the marked bins, has at most $1.03K$ bins, and each of its maximal consecutive runs contains a mark.

Fix such a cover with $r$ runs $[l_i,h_i)$ in normalized time. The number of lengths admitting it is at most
$$
 O((K+1)^{16}4^r). \tag{1}
$$
To prove this write $s_j=(H^j(v)\bmod 2)-(H^j(u)\bmod 2)$ and in dimension $n=r+1$ take the vector
$$
 X_0=3(u-v),\qquad X_i=\sum_{l_i T\le j<h_i T}s_j a^j.
$$
Then $\sum X_i=3a^T(H^T(u)-H^T(v))$. No nonempty subsum vanishes. Without $X_0$ the first nonzero digit has unique lowest 2-adic valuation, and with $X_0$ the sum is positive since $\sum_{0\le j<T}a^j<3$. The condition that every run contains a mark is essential here.

Use [Evertse and Ferretti, Theorem 1.2 and (1.7)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4). As in the earlier argument the forms are coordinates at infinity and 3, and at 2 replace coordinate zero by the total sum. The following bounds for log absolute values in bits are given in units of $T$.

| Row | Infinity | 2 | 3 |
|---|---:|---:|---:|
| 0 | $A$ | $-1$ | 0 |
| $i>0$ | $-(b-1)l_i+.0001/n$ | $-l_i$ | $b h_i$ |

For $T\ge20000n$ the extra real allowance covers the geometric factor 3. Smaller lengths contribute $O(\ln(K+2))$ indices. The sum $S$ of entries is at most
$$
 A-1+1.585\cdot .206+.0001<-.0002.
$$
Subtract each column mean and divide by 4 to define the weights, taking $Q=2^{4T}$. The sum of the column maxima after normalization is less than one since before centering the maxima sum to at most $A+.0001+b$ and $S\ge-1$. All other places contribute at most one to the twisted height. Hence it is at most $2^{TS/n}<Q^{-1/(20000n)}$. The distinguished exceptional subspace is excluded by the nonvanishing subsums. The cited theorem gives $O(4^n n^{12}\ln(6n))$ intervals in $Q$ plus an initial range. Each covers $O(\ln(6n))$ lengths by the growth condition, proving (1).

## Counting covers with multiplicity

For a nonempty binary string of length $m$ let $s$ count ones, $r$ count runs of ones and $B$ count zero bins adjacent to at least one one. When $0<z,u\le1$ and $\lambda>1$ satisfy
$$
 \frac{4z}{\lambda-z}\left(\frac{u}{\lambda}+
 \frac{u^2}{\lambda(\lambda-1)}\right)<1,
$$
the sum of $4^r z^s u^B$ over strings of length $m$ is $O(\lambda^m)$. Indeed, weighting also by $\lambda^{-m}$ and summing over all lengths, each run contributes $4z/(\lambda-z)$ and each internal gap contributes the parentheses since it has one or two adjacent empty bins. Leading and trailing gaps cost bounded geometric factors even if their adjacency penalties are omitted.

* If the original mask has $B\le1.4K$, use the mask itself. With $(z,u,\lambda)=(.16,.6,1.241)$ the sum of the $4^r$ weights on these masks is bounded up to a constant by
$$
 (1.241^5/.16/.6^{1.4})^K<\exp(3.628K).
$$
* Otherwise append any $\lfloor .03K\rfloor$ of the adjacent empty bins to the mask. Every resulting run contains an original mark. Each such scale is counted by at least $\binom{\lfloor1.4K\rfloor}{\lfloor.03K\rfloor}$ covers. This is a count of distinct covers for that one scale, regardless of which other scales share them. Sum (1) over all covers of size at most $1.03K$ using $(z,u,\lambda)=(.095,1,1.31221)$, then divide by this multiplicity. By Stirling the exponential rate is at most
$$
 5\ln(1.31221)-1.03\ln(.095)-.03\ln(140/3)-1.37\ln(140/137)<3.639.
$$

All polynomial factors fit within the claimed exponent 3.64.

## Summing disjoint blocks

Take $t_0=1$, $T_j=\lceil .869 t_j\rceil$ and $t_{j+1}=t_j+T_j$. The growth condition holds after finitely many indices. For $u=H^{t_j}(x)$ and $v=H^{t_j}(y)$ the inequality $u-v\le(3/2)^{t_j}(x-y+1)$ implies $3(u-v)\le2^{A T_j}$ eventually, since $\log_2(3/2)<.585$. The number of complete blocks through $N$ is $J=\ln N/\ln(1.869)+O(1)$. For fixed $0<\epsilon<1$ set $K=\lfloor(1-\epsilon)\ln J/3.64\rfloor$. All but $O(J^{1-\epsilon})$ blocks have more than $K$ disagreements. Summing and letting $\epsilon$ tend to zero proves the bound.

## A consequence at low 5-adic precision

Take $q=5^k$ with $5^{k-1}\ge N$. The [rank at this one prime](five.md) satisfies
$$
 (R_q(N)+1)^2\ge4E_N(7).
$$
The moving edges have differences $a^i/3$ modulo $q$. These are distinct even up to sign because $a^2=4/9$ and $v_5((4/9)^j-1)=1+v_5(j)$ for positive $j$, by the binomial expansion. Indeed a match up to sign at distance $j$ gives $(4/9)^j=1$ modulo $q$, forcing $5^{k-1}\mid j$. Thus no unordered pair of distinct vertices is used twice. Moreover $a=-1\pmod5$, so each edge difference is $2$ or $-2$ modulo 5. No three such signed differences sum to zero modulo 5. The graph on the $m=R_q(N)+1$ visited residues is therefore simple and triangle-free. With $e=E_N(7)$ edges the degrees at either end of each edge sum to at most $m$, as their neighborhoods are disjoint. Summing over edges gives $4e^2/m\le\sum_v\deg(v)^2\le me$, proving the inequality. Choosing the least such $k$ gives $q\le25N$ and rank at least $(\sqrt{1.756}-o(1))\sqrt{\ln N\ln\ln N}$. The loss from counting pairs makes this too weak for a linear rank certificate.

[Integer checks](check_merged.py) verify the numerical inequalities and the adjacency construction on short masks. These checks do not certify any onset in the asymptotic bound.
