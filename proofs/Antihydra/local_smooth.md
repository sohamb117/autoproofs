# A surviving prefix forces an exceptional degree above 81 million

An integer certificate for the actual Antihydra seed. It tests the proposed quantitative use of higher abc in [local_groups.md](local_groups.md). No conjecture is needed for this obstruction.

## Result

At $n=1,000,000$, $q=42,407$ and $D=81,915,000$, on the genuine orbit of seven, there is a family of positive integer lists of length $q$ with these properties.

* The lists are precisely of the local type in section 1 of the result in [the reduction](local_groups.md). All marked copies stay in place. A seed copy moves at most one group left. The endpoint is unchanged. Permutations are allowed.
* Every nonzero homogeneous polynomial of degree at most $D$ is nonzero on some list.
* Every list satisfies $H_*>2^{5000}q! R_*^{1.01}$ after appending the negative sum and reducing to primitive integers.

The height inequality proposed there with exceptional degree **reduced** to $D$ thus fails if required also at this finite horizon. The certified degree is $.04555\ldots q^2$. The proposed degree $q^{2.039}$ is approximately 2.725 billion here. This example lies below the asymptotic cutoff and does not refute the full sufficient condition. Nor does it establish a family at infinitely many horizons. The orbit survives with 499,501 odd inputs of the shifted map, giving final balance 498,503.

## Partition and interpolation

Write $2d_{i+1}=3d_i+w_i$, $d_0=7$, $w_i=d_i\bmod2$. Direct computation gives $J=n-2$ as the last one index. Set $M_i=2^i3^{J-i}$ and $v=d_n/3$. Use the identity
$$
 6\cdot3^{J+1}+\sum_{i=0}^{J}(1+w_i)M_i+2^{J+1}=2^n v.
$$
Send subsets of the copies from the constant 1 in $1+w_i$ one group left, keeping the last digit of each group untouched. The final digit has total coefficient 4. All logarithms below are binary.

Read [the lengths](local_smooth.txt) in order, shortening the final length by one to omit the zero at $n-1$. This prescribes groups $j=m+1,\ldots,q$ with $m=5000$, covering positions $R=85051$ through $J$. The file was found by [the consecutive-block search](whole_search.cpp) with arguments $1000000,26000,85000,15$. Verification uses the lengths alone.

For $j=2,\ldots,m$ put $b_j=\operatorname{bitlength}(\lfloor D/j\rfloor)$ and allocate length $1+b_j$, ending at $R-1$ for $j=m$. This uses 84,963 positions. The first group receives the remaining 88 positions and the initial term. On each suffix group allow every subset of the first 14 seed copies. All suffix lengths are at least 15. On prefix group $j>1$ allow every subset of its first $b_j$ copies. The maximum span after moves is at most $88+26<11\log n$, and $q\log n<.988 n$.

Apply the weighted interpolation lemma of [local_groups.md](local_groups.md) with $\sum_{j=2}^q j r_j\le D$, choosing from right to left. The prefix choice is the binary mask of $r_j$. The suffix ordering will depend on the copies received from the right. The number of choices is sufficient since $\lfloor D/(m+1)\rfloor<2^{14}$. At a fixed suffix, different outgoing masks give distinct values by their first differing position at 2. The rightmost occupied position is fixed independently of this mask, and has coefficient 1, 2 or 4. It gives a common order at 3 smaller than all possible orders to the left. The initial entry exceeds the sum of the others. These are precisely the hypotheses needed in the lemma.

## Computing a uniform bound over the interpolation family

Count the product of primes through $X=26000$ once. It remains to pay for larger primes. A coefficient on a span of $s$ positions costs at most $2+1.585s$ bits after stripping the starting power of two and ending power of three, by the geometric sum. For a group containing the initial term use $3+1.585s$. All these charges may overcount.

Write $M=32$. There are 33 mask states, one each for masks $0$ to $31$, and one state $*$ for all others. For group $j>m$ of length $h$, let $C_j(y,z)$ be an upper cost in integer bits given incoming and outgoing states $y,z$. When either is $*$ use $\lceil 2+1.585(h+t)\rceil$, with $t=14$ if the incoming mask is large and 5 otherwise.

For two small masks let $A$ be the coefficient of the original group after stripping powers, with the extra $2^h$ added for the final group. Define $S(z)=\sum_{i=0}^4 z_i2^i3^{4-i}$ using mask bits from least significant up. Charge the large-prime part of
$$
 3^5 A + 2^h S(y)-3^h S(z).
$$
Padding the span when no mask is received affects only powers of 3. The program removes powers of two and uses bit length if the result still exceeds 64 bits. Otherwise it divides by small primes and charges zero for a residual at most $X$, or its bit length for a larger one. The modular inverse test for odd $p$ is exact because $u p^{-1}\bmod 2^{64}\le\lfloor(2^{64}-1)/p\rfloor$ precisely when that residue multiplied by $p$ without overflow equals $u$. All unevaluated residuals give upper bounds.

### Ordering the choices

In units of $10^{-4}$ bits, set $V_m(y)=0$. For each $j>m$ and incoming $y$ sort the 33 numbers
$$
 10000 C_j(y,z)+V_{j-1}(z)
$$
in increasing order to obtain $a_0,\ldots,a_{32}$. Set
$$
 V_j(y)=\max_{0\le r\le32}(a_r-11jr).
$$
Use one representative of each state in this order, then all remaining masks of state $*$ in any order. For every such later index its value before subtracting $11jr$ equals the value of the already listed representative. Thus for the selected masks the actual suffix cost is at most
$$
 \frac{V_q(0)+11\sum_{j>m}jr_j}{10000}
$$
by telescoping. This ordering is computed from left to right and used from right to left. The potential includes all possibilities in the interpolation proof, avoiding enumeration of its tuples.

### Prefix overlap and final inequality

Copies received from the suffix extend the prefix by at most 14 positions. Each nonempty outgoing prefix mask extends another group by at most $\operatorname{bitlength}(r_j)$ positions. Charge
$$
 E=\sum_{j=2}^m\max\left(0,\max_{1\le b\le b_j}
 (15850 b-11j2^{b-1})\right).
$$
As $r_j\ge2^{b-1}$ for a nonzero mask of bit length $b$, the total extra prefix span cost is at most $(E+11\sum_{j\le m}jr_j)/10000$. This accounts for overlaps even if every boundary moves.

Let $g$ be the tuple gcd, $P$ the primorial bit length and $F$ the bit length of $q!$. Since the last entry is prime to 3, the first group's coefficient bound saves $\log g$ after normalization. The complete estimate is
$$
 \log R_*\le\log v-\log g + B,\qquad
 B=P+\lceil2+1.585(R+14)\rceil+2m+
 \left\lceil\frac{V_q(0)+11D+E}{10000}\right\rceil.
$$
Subtracting from $\log H_*=n+\log v-\log g$ shows the margin above the factorial term in bits is at least
$$
 n-F-\left\lceil\frac{\operatorname{bitlength}(v)+101 B}{100}\right\rceil.
$$

## Reproduction

Use the [C++17 verifier](check_local_smooth.cpp) with GMP and assertions enabled, from this directory. On systems with Homebrew GMP the compiler may also need the corresponding include and library flags.

~~~sh
c++ -O3 -std=c++17 check_local_smooth.cpp -lgmp -o /tmp/ahcert
/tmp/ahcert <local_smooth.txt
~~~

The verifier run gave $P=37234$, $F=590710$, $\operatorname{bitlength}(v)=584964$, $E=33986048$, $V_q(0)=1144689681$ and rounded combined charge 207975. The resulting lower bound is **9499 bits**, exceeding the required 5000.
