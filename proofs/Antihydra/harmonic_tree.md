# A positive-dimensional obstruction arbitrarily close to seven's phase

This is a computer-assisted proof about the [one-frequency test](harmonic.md). It excludes a uniform approach to that test. It does not produce a failure of Antihydra. Neither GRH nor abc is required.

Let $\beta=3/2$, $d_0=7$, $d_{i+1}=\lceil3d_i/2\rceil$, $K=\lim_i d_i/\beta^i$, and put
$$
 f(x)=\cos(\pi x)+\tfrac54\sin(\pi x),\qquad
 S_{j,n}(y)=\sum_{i=j}^{n-1}f(\beta^i y),\qquad
 \theta=(1+\sqrt5)/6.
$$
A first failure at $n$ would force $S_{j,n}(K)>\theta(n-j)-7$ for all $j<n$. The exact phase stays at distance at least $1/3$ from the odd integers at all times, which uniquely specifies it in $[7,8)$.

## Result

For every integer $L\ge0$ there is a compact set $Y_L\subset [7,8)$ of phases satisfying the following properties.

* Each $y\in Y_L$ agrees with the integer parts $d_i$ for $0\le i\le L$, and $|y-K|\le(2/3)^L$.
* At $i<L$ the phase $\beta^i y$ stays at least $1/3$ from odd integers. At **every** time it stays at least $1/20$ from them.
* For all $n>j\ge L$,
$$
 S_{j,n}(y)\ge .55(n-j)-136 .
$$
In particular the lower limit of the full average is at least $.55>\theta$.
* The Hausdorff dimension of $Y_L$ is at least $\ln2/(27\ln(3/2))>.0633$.

The same dimension bound holds after excluding $K$ itself. This is a statement about real phases. Except possibly for $K$, none can obey the exact $1/3$ condition forever.

**All suffixes, including short ones.** For each such $y$, let $D_n=S_{0,n}(y)-\theta n$. Its lower linear growth rate is positive, so there are infinitely many new strict record times $n$. Move each record forward at most two places to $N\equiv1\pmod3$. Since $|f|\le\sqrt{41}/4<1.601$, even two extra steps lose less than $4.29$ in $D$. Thus for every $j<N$, $D_N-D_j>-7$. This gives infinitely many endpoints meeting the entire necessary harmonic signature of first failure. This argument does not say that the parity balance fails.

**Precision required by a uniform half-window argument.** For any $N\ge26000$ use $L=\lfloor N/2\rfloor$. Then $h=N-L\ge13000$ and $.55h-136>\theta h-7$. Even exact avoidance for the initial half and exponential proximity to $K$ allow failures of the proposed upper bound on the other half. For each fixed neighborhood of $K$, taking $L$ large enough also gives a set of the stated dimension inside it.

## 1. Finite branching statement

Put $R=.95$ and $I_k=2k+[0,R]$ for nonnegative integers $k$. Call $(j,m)$ usable from $k$ if $1\le j\le27$, $m\ge0$ is integral, and

1. $\beta^{-j}I_m\subset I_k$,
2. each $\beta^{-h}I_m$, $1\le h\le j$, lies within distance $R$ of an even integer,
3. $\sum_{h=1}^j f(\beta^{-h}(2m+u))\ge .55 j$ for **all** $0\le u\le R$.

**Verified lemma.** Every $I_k$ contains two disjoint usable inverse images, possibly of different depths. The verification details and reproduction commands appear below.

The key compression is that the test to depth $j$ depends only on $k\bmod 2^j$. Adding $2^j v$ to $k$ translates the terminal index $m$ by $3^jv$. Every intermediate argument changes by an even integer. Shorter usable images translate in exactly the same way relative to the starting interval. Thus a disjoint pair certifies a full residue class without any need to examine its descendants.

**Entering the construction.** At time $L$ use the open-ended unit cell $d_L+[0,1)$. If $d_L$ is even, it contains $I_{d_L/2}$. If $d_L=2k+1$ is odd, the separate entry check gives an interval $\beta^{-11}I_m\subset[2k+1,2k+2]$ obeying the distance requirement in item 2. This depends only on $k\bmod 2048$. The right endpoint of $\beta^{-11}I_m$ cannot be integral because $R=19/20$ and the factor 5 in the denominator survives multiplication by $(2/3)^{11}$. At every earlier index $i<L$ writing $\beta^i y=d_i+q_i$ gives $q_i=(w_i+2q_{i+1})/3$ with $w_i=d_i\bmod2$ and $q_L\in[0,1)$. Hence these integer parts are correct and obey the stronger avoidance condition.

## 2. Iteration

Use both children of each interval at every stage, pulling back by the total elapsed time. The compact intersection defines $Y_L$. Each complete block contributes at least $.55$ per step. A partial window may lose the entry segment (at most 11 steps) and two incomplete blocks (at most 26 steps each). Thus the loss from $.55$ times its length is below $63(.55+1.601)<136$.

At each split the relative gap between the two child intervals is at least $1/(100\cdot3^{27})$ in the phase coordinate at that node. Indeed endpoints relative to $2k$ have a common denominator dividing $100\cdot3^{27}$. At generation $r$ the gap between distinct intervals in the original coordinate is consequently at least $c_L\beta^{-27(r-1)}$, where $c_L=\beta^{-(L+11)}/(100\cdot3^{27})$. Assign equal mass to the two branches. An interval shorter than that gap has mass at most $2^{-r}$. Choosing consecutive scales gives a bound $C_L|I|^{\ln2/(27\ln\beta)}$ for small intervals $I$. Summing over any cover proves the dimension claim.

## 3. A lower bound that rules out a positive moment method

Let $U$ be any fixed open interval containing $K$, and use
$$
 V_n=\{y\in U\cap[7,8):\operatorname{dist}(\beta^i y,2\mathbb Z+1)\ge1/20\ \text{for }0\le i<n\}.
$$
For every fixed $s\ge0$ the construction implies
$$
 \liminf_{n\to\infty}\frac1n\ln\left(\beta^n\int_{V_n}
 \exp(s[S_{0,n}(y)-\theta n])\,dy\right)
 \ge \frac{\ln2}{27}+s(.55-\theta)>0. \tag{4}
$$
Choose $L$ with the full starting cell in $U$ after rescaling. Stop each branch after its first complete block ending at or beyond $n$. There are at least $2^{\lfloor(n-L-11)/27\rfloor}$ disjoint intervals for large $n$. Each has length at least $R\beta^{-n-26}$, and on the entire interval $S_{0,n}\ge .55n-O_L(1)$ by the block estimate. Integration gives (4).

This scale matters because $S_{0,n}$ changes by at most $10.2$ on a displacement $\beta^{-n}$, by the derivative bound and geometric summation. A small upper bound on the normalized moment could exclude a high value at $K$ by positivity. Equation (4) rules out that route with only the displayed weak avoidance or no avoidance. It leaves open stronger arithmetic restrictions or signed estimates at $K$ itself.

## 4. Reproducing the certificate

Run in this directory with Python 3 and a C++17 compiler supporting 128-bit integer arithmetic.

```sh
c++ -std=c++17 -O3 check_harmonic_tree.cpp -o /tmp/htree
python3 harmonic_grid.py | /tmp/htree
python3 check_phase_entry.py
```

The [grid generator](harmonic_grid.py) bounds $\pi$ by the alternating arctangent series in Machin's formula. The degree-24 Taylor polynomials on $[0,\pi]$ bound $f$ at the first 4096 grid points $j/4096$ and the second half follows by $f(x+1)=-f(x)$. Since $|f'|<5.1$, the generator checks that argument, truncation and nearest-grid errors together are below 624 millionths. Subtracting 625 after rounding to the nearest millionth gives a lower bound throughout each grid cell.

The [tree verifier](check_harmonic_tree.cpp) uses integer endpoints throughout. For $a=3^j,b=2^j$, write $ak=bq+p$, $0\le p<b$, and $m=q+d$. Relative to $2k$ in units of $1/(100a)$ the candidate interval has endpoints $200(db-p)$ and $200(db-p)+95b$. This gives the loop bounds. For the distance test let $z$ be the centered remainder of $2^hm$ modulo $3^h$. The condition is $-95\cdot3^h\le200z\le95(3^h-2^h)$. The [odd entry verifier](check_phase_entry.py) uses the same condition.

For the reward test the nine equally spaced values of $u\in[0,R]$ must have certified sum at least $.55j+.031251$. The absolute second derivative of the sum with respect to $u$ is at most $\pi^2(\sqrt{41}/4)\sum_{h\ge1}(2/3)^{2h}<12.8$. Linear interpolation therefore loses at most $12.8(R/8)^2/8<.03125$. All estimates are one-sided. A rejected candidate need not actually violate the lemma.

The verifier tracks the common intersection of qualified intervals at each node. When a new interval is strictly disjoint from the intersection, it is strictly disjoint from an earlier interval attaining one of its endpoints. It then stops that residue class. The largest power of three is $3^{27}<8\cdot10^{12}$. Products of indices with powers and grid scaling use 128 bits. All 64-bit scaled endpoints and grid numerators before that scaling have magnitude below $10^{16}$.

| Depth | Unresolved classes at that depth | Covered classes modulo $2^{27}$ |
|---:|---:|---:|
| 7 | 124 | 4,194,304 |
| 17 | 6,067 | 128,005,120 |
| 23 | 384 | 134,211,584 |
| 25 | 28 | 134,217,616 |
| 26 | 2 | 134,217,724 |
| 27 | 0 | 134,217,728 |

The run checked 67,642,922 candidate intervals and all 2,048 odd entry classes.
