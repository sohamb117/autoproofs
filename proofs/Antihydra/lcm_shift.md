# Recovering the direction by growth of two least common multiples

This unconditional argument builds on the common shifts from [the global squareclass test](global_shift.md). It concerns a growth comparison, with an explicit error smaller than one step on the entire prefix. It does not prove the comparison always favors survival.

## Result

Fix $N\ge20$ and write $d_0=7$, $d_{i+1}=\lceil 3d_i/2\rceil$, $w_i=d_i\bmod2$, $E_n=\sum_{i<n}w_i$. For $u\ge1$ form the two paths
$$
 D_i(u)=d_i+2^{N-i}3^iu,\qquad X_i(u)=D_i(u)+1.
$$
Equivalently start at $7+2^Nu$ and $8+2^Nu$ and iterate ceiling and floor respectively. All input parities through $N-1$ agree with those of the unshifted paths. For $Y=D,X$ put
$$
 L_Y(u,n)=\operatorname{lcm}_{0\le i\le n}Y_i(u),\qquad
 R_Y(n)=\frac{\prod_{u=U+1}^{2U} L_Y(u,n)}{\prod_{u=1}^U L_Y(u,n)},\qquad
 C=\binom{2U}{U}.
$$
With $U=N^3$ and for every $1\le n\le N$,
$$
 \left|\log_C R_D-(1+E_n)\right|<1/6,\qquad
 \left|\log_C R_X-(1+n-E_n)\right|<1/6.
$$
In particular
$$
 \boxed{3E_n\ge n\quad\Longleftrightarrow\quad R_D(n)^4>C\,R_X(n)^2.} \tag{1}
$$
Indeed $2\log_C R_D-\log_C R_X$ differs from $1+3E_n-n$ by less than $1/2$. At first failure this integer is zero. A sufficient inequality for nonhalting is (1)'s right side just at $n=N$ for each $N\ge20$ congruent to one modulo three, together with the finite check. A single path also suffices by rounding.

There is a second version with $U=3^N N^8$, $Z=2\cdot3^N N^4$. Replace each lcm by the product of **distinct primes above $Z$** dividing any path entry in the indicated prefix. Both bounds and (1) hold again. No estimates on the distribution of primes are assumed.

## Why the average leaves a one-step gap

All logs below are binary. Write $\Delta f=\sum_{u=1}^U(f(u+U)-f(u))$. Use one representative at time zero for each path, and one for every new endpoint thereafter, as in the global shift argument. A left endpoint moves when $w_i=1$ and a right endpoint moves when $w_i=0$. At a stationary step the corresponding value is multiplied by $3/2$. Hence a path has $r$ representatives, where $r=1+E_n$ or $1+n-E_n$. For primes above three only these representatives matter. Each has the form
$$
 V_i(u)=2^{N-i}3^i(u+c_i),\qquad 7/2^N\le c_i\le 8/2^N .
$$
By telescoping the products of $u$ and $U+u$,
$$
 \left|\sum_i\Delta\log V_i-r\log C\right|
 \le (N+1)8\,2^{-N}(1+\ln U)/\ln 2 <1.
$$
The last inequality holds for either choice of $U$, using $1+\ln U<4N$ for the larger and $N\ge20$. For $p>3$, each condition $p^a\mid V_i(u)$ holds in one residue class modulo $p^a$. The difference between the counts in two intervals of the same length is at most one for every such class.

### All primes, $U=N^3$

For a fixed $p>3$ and $a\ge1$, the log loss in passing from product to lcm, in units of $\log p$, is the number of satisfied conditions in excess of one, or zero if none. Partition the conditions by the residue class they specify. A class of multiplicity $k$ contributes $k-1$ when it occurs. Its difference over the two ranges is at most $k-1\le\binom{k}{2}$ in magnitude. Whenever two conditions agree for $i<j$, $p^a$ divides
$$
 \delta_{ij}=2^{j-i}V_j(u)-3^{j-i}V_i(u).
$$
The shift cancels. The nested intervals $(2/3)^i[d_i,d_i+1]$ show $0<|\delta_{ij}|\le3^{j-i}$ for distinct representatives. Thus the total error from repeated prime powers above three is at most
$$
 \sum_{i<j}\log|\delta_{ij}|\le(\log 3)\frac{N(N+1)(N+2)}6.
$$
Here the sum may be enlarged to all times $0,\ldots,N$. This bounds the **difference** of the losses directly.

For $p=2,3$ use the same count comparison individually on all representatives and on the lcm. For 2 a representative has constant valuation unless $2^{N-i}$ divides its unshifted value. In that case the path is stationary from there until $N$ since each step removes a factor of two. Thus at most one representative varies, and the maximum along the path is the maximum of a fixed bound and that one varying valuation (stationary steps decrease it). For 3 the new representatives introduced after time zero are nonzero modulo 3, and each stationary step adds one to the valuation. Only the initial representative can vary. The maximum is then the maximum of fixed values and the initial valuation plus a fixed run length. For either prime each superlevel of the maximum or the single varying representative is constant or specifies one residue class after dividing out the common prime power. The difference between the product and lcm corrections is therefore bounded by $4\log(\max_{u,i} X_i(u))\le10N$ over the two primes, using $X_i(u)\le (2U+1)3^N$.

Combining these bounds gives
$$
 |\log R_Y-r\log C|<1+1.585\,N(N+1)(N+2)/6+10N
 <(2N^3-\log(2N^3+1))/6\le(\log C)/6.
$$
The middle inequality holds at 20 and the margin increases thereafter, for example by dividing through by $N^3$. The last inequality uses the central term in the binomial expansion.

### Only large primes, $U=3^N N^8$

Here every entry is below $Z^2$ and $Z>3^N$. Thus a prime above $Z$ occurs only to the first power in each representative, and it cannot divide two representatives by the determinant bound. The log of the large-prime product is the sum over representatives after removing small-prime powers. For each representative and prime $p\le Z$, count each power separately. Its condition on $u$ is empty, constant or one residue class. The total difference per representative per prime is bounded by $\log((2U+1)3^N)<6N$. Thus even counting **all** integers up to $Z$ gives error
$$
 1+6N(N+1)Z<1+.05U<(\log C)/6
$$
for $N\ge20$. This proves the second version.

## Checks and limitation

[The integer script](check_lcm_shift.py) computes the full lcms in the first version, certifying the product comparisons by bounding logs via bit lengths of products in groups of 64. At $N=16$ (below the uniform cutoff) and $N=20$ it checks all prefixes for seven and for the adversarial initial value 21. The former has ten odd inputs through 16 and passes every prefix. The latter has seven through 16 and fails the balance comparison at lengths 4, 5, 6, 7 and 10. The derivation of the stated constants is for seven. The larger-shift prime version is proved by bounds, without enumerating its shifts.

The test compares growth on adjacent shift ranges. Arithmetic cancellation controls duplicate prime factors and supplies the error bound. The number of distinct moving endpoints is still what determines the sign. A proof that the left growth dominates at every candidate horizon remains open.
