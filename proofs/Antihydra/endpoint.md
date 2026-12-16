# A small exceptional set can contain its least positive representative

This is an obstruction to deducing a decision about 8 from [the local dispersion estimate](localization.md). It does not give a failure for 8.

## Result

Fix $d=16384$, $r=12288$, $\ell=7680$. There are arbitrarily large $L$ for which the exact lattice certificate passes, the fraction of local-deficit seeds in **every** residue class modulo $2^L$ is below $2^{-46}$ in the experiment of the previous note, and nevertheless the following is true.

For **every surviving parity prefix of length at most $N/4$**, where $N=L+d+r$, there is a seed $1\le x\le2^L$ starting with those bits that first fails at $N$. Thus it is the least positive representative of its own class modulo $2^L$. This includes any already verified surviving prefix of 8 once $N$ is sufficiently large. The resulting seed is not required to be 8 or even close to it in the ordinary real metric.

The construction also works with an exact separation test for arbitrarily large $d$ along multiples of 32, with $r=3d/4$, $\ell=15d/32$ and exponentially decreasing upper bounds on the local-deficit fraction.

## 1. Arranging the lengths

Put $m=L+d$. The lattice in (1) of the previous note depends only on $3^m\bmod 2^{r+\ell}$. For the fixed numerical certificate, constrain $m$ to equal $2^{38}+d$ modulo $2^{r+\ell}$. Euler's theorem suffices to preserve the lattice. Also require $N=m+r\equiv1\pmod3$. The Chinese remainder theorem gives arbitrarily large such $L$.

For the claim with growing $d$, fix each sufficiently large multiple of 32 in turn. Write $T=r+\ell$ and take $m$ uniformly over a period modulo $2^T$. For each $0<v<2^\ell$ write $j=v_2(v)$. Then $3^m v/2^j$ is uniform on a coset of size $2^{T-j-2}$ modulo $2^{T-j}$ because 3 has that order for $T-j\ge3$ (square repeatedly, starting with $3^2-1=8$). There are at most $3\cdot3^\ell/2^j$ integers of absolute value less than $3^\ell/2^j$. The union bound for the excluded rectangle therefore costs at most $12\cdot 3^\ell/2^r=o(1)$. It suffices to take $v>0$ by sign symmetry. Choose a good $m$ and again use the Chinese remainder theorem. The exponential fraction estimate follows from (2) of the local note with $p=0.47$ and $z_*=9/50$. In fact
$$
 (3/4)\log_2(59/50)+(7/12-0.47)\log_2(50/9)<15/32.
$$
The gap in the first $d$ bits is also strict since $h_2(0.47)<1$.

## 2. Many neutral triples

Start with an arbitrary surviving prefix of length $h\le N/4$. Here bits are ordinary parity bits, 0 for an even input and 1 for an odd input. Append evens until the balance is at least 2 if necessary, then append odds down to balance exactly 2. This never fails. The length $s$ so far is at most $3h+2$, since the original balance is at most $2h$. It satisfies $s\equiv1\pmod3$ since the balance is 2. Fill the next $N-s-3$ places with triples, each independently 101 or 011. Both keep the path safe and preserve balance 2 at the end of the triple. Finish with 111. This gives first failure at $N$.

The seed residue of any resulting word $e$ is
$$
 x\equiv\sum_{i<N} e_i 2^i3^{-i-1}\pmod{2^N}.
$$
Changing a single triple at $i=s+3j$ from 011 to 101 adds $2^i3^{-i-2}$. We will show that the random seed residue divided by $2^N$, viewed on the circle, becomes uniform in distribution as $N$ grows, uniformly in the initial prefix. Since $d,r$ are fixed while $L$ tends to infinity, the open interval $(0,2^{-(d+r)})$ then has positive probability. This gives the required strict bound $0<x<2^L$.

## 3. Decay at each fixed frequency

Take any fixed nonzero integer frequency $a$. Define $t_j$ as the centered representative of $a3^{-i-2}$ modulo $2^{N-i}$ and $y_j=t_j/2^{N-i}$, where $i=s+3j$. Independence of the triple choices gives the absolute Fourier coefficient
$$
 \prod_j |\cos(\pi y_j)|.
$$
For neighboring triples, $27y_{j+1}-8y_j$ is an integer. If both magnitudes are less than $1/35$, that integer is zero, so $t_j=27t_{j+1}$.

Discard at most a fixed number of final triples for which $N-i\le v_2(a)$. On those retained all the $t_j$ are nonzero. A run of $u$ consecutive small magnitudes starting with $B=N-i$ therefore has $27^{u-1}\le |t_j|\le2^B$, so $3u\le3+B/\log_2 3$. After that run and at most one following large magnitude the remaining bit length is at least $(1-1/\log_2 3)B-6$. It starts at $N-s\ge N/4-2$ and must end at a bounded value depending only on $a$. Thus the number of large magnitudes tends to infinity uniformly, indeed at least logarithmically. At each one the product gains a factor at most $\cos(\pi/35)<1$.

Every fixed nonzero Fourier coefficient therefore vanishes in the limit. For completeness, choose a continuous nonnegative tent supported strictly inside the desired interval and approximate it uniformly by a trigonometric polynomial to less than one quarter of its positive integral. The finitely many nonconstant frequencies vanish uniformly. The expectation of the tent is eventually positive, as required. No claim is made of a practical threshold when $d+r$ is large.

## 4. A finite example at a different scale

Run `python3 endpoint_check.py` from this directory. It uses $L=1008$, $d=16$, $r=12$, $\ell=7$, and the first 600 parity bits of seed 8. The Euclidean separation test passes. A meet-in-the-middle search over 32 neutral triples finds a 1008-bit positive integer. The script checks that it is congruent to 8 modulo $2^{600}$, is below $2^{1008}$, survives through step 1035 at balance zero, and fails at step 1036. This small example tests the construction and separation, not the numerical $2^{-46}$ fraction bound at the larger parameters.

The missing ingredient for Antihydra is information distinguishing the **same small integer 8** through all scales. Both a large prescribed prefix and least-representative status are compatible with late failure when the seed can grow.
