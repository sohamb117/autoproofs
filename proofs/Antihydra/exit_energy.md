# A single integral for the shifted seed seven

This is a sufficient test with a fixed numerical gap, and a separate exact Lipschitz test. The infinite integral's upper bound is open. All the reductions in this note are elementary.

## Definition by first exit

Set $\beta=3/2$, $a=2/3$. For $7<y<8$, inspect the centered residues $r_i$ of $\beta^i y$ modulo 2 in $[-1,1)$. Stop at the first $j$ with $|r_j|>2/3$. If $r_j<0$, set
$$
 v(y)=\beta^{\#\{i<j:r_i>0\}}.
$$
Otherwise put $v(y)=0$. Set it to zero on nonexits and points ever hitting a sector boundary or integer. These exceptions have measure zero. Put $V(y)=\int_y^8 v(t)\,dt$. This uses the [exit sectors](exit_law.md) with no unknown phase or parity input.

**Sufficient bound for Antihydra**
$$
 \boxed{\int_7^8 v(y)^{3/2}\,dy\le 2.}
$$
In fact failure forces a value above $2.485$. The estimate need only be proved for this particular unit interval. For $[21,22]$ the analogous integral already exceeds $2.46$ on exits before time 16.

## Proof and sharp slope test

Let $d_0=7$, $d_{i+1}=\lceil\beta d_i\rceil$, $w_i=d_i\bmod2$, $E_n=\sum_{i<n}w_i$, $B_n=3E_n-n$. The original Antihydra orbit is $d_i+1$. After $n$ successful sector tests the remaining interval up to endpoints is
$$
 I_n=[L_n,R_n]=a^n[d_n,d_n+1].
$$
Indeed a surviving odd integer part loses its left third and an even one its right third. The remaining part maps onto the next unit interval. Thus the nested intervals shrink to a single $K$. Both types of cut occur infinitely often since a constant even tail would force $d_i$ divisible by all powers of two, and a constant odd tail would do the same to $d_i+1$.

At a left cut $j$, the interval $J_j=(L_j,L_{j+1})$ has length $a^j/3$, density $\beta^{j-E_j}$ and mass $a^{E_j}/3$. All right cuts have zero mass. Summing the geometric series gives
$$
 V(L_n)=a^{E_n},\quad V(7)=1,\quad V(K)=0.
$$
On each left cut the maximum limiting magnitude of the slope of $V^3$ occurs at its left end and equals $3\beta^{-B_j}$. The next left cut after or at any $n$ has balance at most $B_n$. By absolute continuity,
$$
 \operatorname{Lip}(V^3)=3\sup_{n\ge0}\beta^{-B_n}.
$$
Hence survival is equivalent to Lipschitz constant exactly 3. Failure forces at least $9/2$. The multiplier 3 gives $B_6=-3$, so the constant there is at least $81/8$.

The integral on cuts before time $m$ is
$$
 P_m=\tfrac13\sum_{j<m,\ w_j=1}\beta^{-B_j/2}.
$$
For any $n$, Hölder's inequality on $I_n$ gives
$$
 \int_{I_n}v^{3/2}\ge \frac{V(L_n)^{3/2}}{|I_n|^{1/2}}=\beta^{-B_n/2}.
$$
Thus any failure at $n\ge m$ forces the full integral to be at least $P_m+\sqrt{3/2}$. Already $P_9>1$ and the first nine steps survive. [Integer checks](check_exit_energy.py) give $P_{100}>1.26060$ and
$$
 1.2606820473429<P_{10^6}<1.2606820473435.
$$
The check also verifies survival to that horizon. It gives no upper bound on the remaining integral. A surviving word with repeated zero balances could even have divergent integral.

## The proposed critical tilt

Let $q=\ln2/(3\ln\beta)$ and $G=(32/27)^{1/3}$. On a left cut substitute $u=V(y)$ to obtain
$$
 \frac{2q}{1-a^{2q}}\int_{J_j}v^{1+q}V^{2q-1}\,dy
 =\beta^{-q B_j}
 =\frac{(4/3)^{j-E_j}(2/3)^{E_j}}{G^j}.
$$
So the proposed normalized product is an exact mass for a different moment of this same function. A failure at $n$ forces its remaining normalized integral to be at least $2^{1/3}/(1-2^{-2/3})$, by counting subsequent left cuts. The $k$th such cut starting from $k=0$ has balance at most $-1+2k$.

## A frequency estimate that would suffice

Extend $v$ by zero. Let $F(\xi)=\int v(y)e^{-2\pi i\xi y}\,dy$. A concrete sufficient condition is
$$
 |F(\xi)|\le 100(1+|\xi|)^{-0.34}\qquad (|\xi|\ge1).
$$
Indeed for an interval of length $h\le1/2$ centered at $c$, the kernel $[\sin(\pi(y-c)/h)/(\pi(y-c)/h)]^2$ is at least $4/\pi^2$ there. Its Fourier transform has magnitude $h(1-h|\xi|)_+$. Integration gives mass at most $800 h^{.34}$, using $|F|\le1$ at low frequencies. At $h=a^n$ and $n\ge10^6$ this is less than $h^{1/3}$, impossible if $B_n<0$.

More precisely the supremum of $\gamma\in[0,1]$ with $F(\xi)=O((1+|\xi|)^{-\gamma})$ equals $\liminf E_n/n$. The kernel argument proves one direction for every $\gamma<1$. For the other, take $\beta^n\le|\xi|<\beta^{n+1}$. The tail has mass $a^{E_n}$, and $v$ on $[7,L_n)$ is nondecreasing up to null sets and bounded by $\beta^{n-E_n}$. Integration by parts including its two endpoint jumps bounds the prefix transform by $\beta^{n-E_n}/(\pi|\xi|)$. This proves the claim. The rate alone loses finite horizons.

## Arithmetic limitation

The [separation estimate](distance.md), if used as stated, gives every logarithmic moment $\int v\log^k(2+v)<\infty$ for fixed $k>0$. Indeed $a^{E_j}$ then decays faster than every power of $j$ and $\log(2+v)=O(j+1)$ on $J_j$. Even finiteness of $\int v^{1+\epsilon}$ for a single fixed $\epsilon>0$ would imply $\liminf E_n/n\ge\epsilon/(1+\epsilon)$ by the same Hölder argument. This spells out the gap between sparse-run bounds and the desired integral.
