# An obstruction with the correct seed, parity threshold and binary block coefficients

The [height target](toggles.md) cannot be justified by bounds on the radical, the number of summands and the approximate positions of the powers of 3 alone. Here is a finite certificate. It concerns a **modified recurrence**, not a failing orbit of Antihydra.

Use $d_0=7$, $w_i=d_i\bmod2$ and allow
$$
 2d_{i+1}=3d_i+3^{e_i} w_i,\qquad 0\le e_i<6\,000\,000.
$$
Each exponent is constant on one block. All states are positive integers. There is a choice with the following simultaneous properties.

* The first 10,005 steps are precisely the original orbit, with $e_i=0$.
* The score $3\sum_{i<t}w_i-t$ first becomes negative at $n=444129771958$.
* Keep the seed term $7\cdot3^n$ separate and combine consecutive marked terms $2^i3^{n-1-i+e_i}$ as specified below. This gives $q=13690313212<1.5 n/\log_2 n$ positive entries and a negative entry $-2^n d_n$.
* For every nonzero homogeneous polynomial of degree at most $\lfloor q/180\rfloor$ in the positive entries, some such grouping and permutation avoids it. All the lists after primitive reduction satisfy
$$
 H_*>2^{.04n}(q!/4^q)R_*^{1.01}.
$$
Thus relaxing the equality of the two exponents' sum to an interval of width less than $.000014n$ already admits this obstruction. The factor $3^{e_i}$ is huge in ordinary size. The approximation here is only in normalized exponents. The construction makes no claim about a fixed smaller displacement such as one.

## How to force the parity block

Let a binary word of length $\ell$ start and end with a one. Adjoin zeros to reach length $m$. Put
$$
 C=\sum_{i<\ell}w_i2^i3^{\ell-1-i}.
$$
At any odd input $d$, if
$$
 3^m d+3^{m-\ell+e}C\equiv 2^m\pmod{2^{m+1}}, \tag{1}
$$
then the word is realized exactly and the next input is odd. Indeed the prescribed affine composition ends at an odd integer. A first half-integral intermediate value would have its reduced denominator doubled at every subsequent step. Integrality then forces all the parities since the two multipliers $3,3^e$ are odd. The required residue for $3^e C$ is odd.

**Regular blocks.** Take $\ell=22$, $m=33$ or 34, and either 10 or 11 ones. Require the score never to dip below zero during the 22 digits, measured locally. For each choice of the number of ones, every odd target modulo $2^{35}$ has a representation $3^e C$ modulo that power with $e$ in **any** interval of 2,900,000 successive nonnegative integers. This also gives coverage at lower precision.

To check this, the odd residues are $b3^j$ for $b\in\{1,5\}$ and $j$ modulo $2^{33}$. This follows by repeated squaring from $v_2(3^2-1)=3$ and the two residue classes of powers of 3 modulo 8. In each coset sort the logs of available $C$ and find the maximum cyclic gap. The logs need not fill the group. Subtracting them from any target log preserves the maximum gap.

| Ones | Coset representative | Words | Maximum gap |
|---:|---:|---:|---:|
|10|1|31183|2843435|
|10|5|50192|1767219|
|11|1|51182|2067759|
|11|5|77686|1355075|

Two independent enumerations give the same table. [The Python certificate](verify_diagonal.py) uses baby steps and giant steps. Its condition $i_j\le3j$ for zero-based ordered one positions is exactly the score test immediately before each one, and the final local balance at length 22 is positive. [The C++ enumeration](diagonal.cpp) checks every prefix directly and lifts each log bit by bit.

**Short blocks.** Take $m=9$ and either 111 or 1011 with trailing zeros. Their coefficients are 19 and 47 in opposite cosets. The 512 products using $0\le e<256$ cover every odd residue modulo 1024, as checked in [the parameter certificate](check_diagonal.py). Both words followed by zeros have zero total score and never go negative within the nine steps.

## Assembling the word

The exact prefix ends at odd $d_{10005}$ with 4955 marks and balance 4860. Append $M=2^{27}$ cycles, each consisting of a short block then 100 regular blocks. Append another 100000 regular blocks. Only the final block has length 34. All other regular blocks have length 33. The first 1620 regular blocks use 10 marks, the rest 11. With $G=3000000$, use $G\le e<2G$ in regular blocks except the last, where $0\le e<2900000$. This is possible from every successive odd input by (1). In the short blocks use the preceding 256 choices.

The 10-mark blocks spend three points each, never reaching their minimum before the end of the zero tail. They exactly exhaust the initial balance. Each later regular block is neutral except the final one, which reaches minus one on its last step. Consequently $n=10005+3309M+33\cdot100000+1$. The construction is inductive. No direct simulation of $n$ steps is claimed.

## Exceptional polynomials

Keep the prefix marks as singletons, use one group per regular block, and split each short block's three atoms into two groups by either of the two cuts. The number of entries is $q=1+4955+102M+100000$. All entries are distinct by their 2-adic orders, except that the first singleton and seed have the same order but different values. Inside a short block the three atoms decrease strictly. The possible pair intervals in the [moment lemma](toggles.md) are disjoint. Indeed consecutive short blocks start 3309 positions apart. In units of the first atom of the earlier block, its smallest atom is at least $(2/3)^3$, while the sum of the later atoms is at most $3\cdot 3^{255}(2/3)^{3309}$. Thus the moment lemma applies with $M>q/180$.

## Height accounting

All logs are binary. The last regular group has 3-adic order $34-22+e<G$ since $3\nmid C$. All other groups have order at least $G$ by their exponents or the 100000 trailing regular blocks. The gcd divides $7\cdot3^G$ by the seed and the last group. Write $v=d_n$. Summing all possible atoms gives $v\le 8(3/2)^n 3^{2G}$. Beyond $42v$, the log radical is bounded by
$$
 S=1000+35\left(\binom{20}8+\binom{20}9\right).
$$
Each distinct regular coefficient costs less than 35 bits and only once. The short group coefficients are below 81, covered by the first 1000 bits even with the crude product of integers up to 81. Hence
$$
 \log H_*-1.01\log R_*
 \ge n-3-1.585G-.01(3+.585n+3.17G)-1.01(6+S).
$$
Since $q<2^{34}$, integration of $\log t$ gives $\log(q!/4^q)\le30.56q+36$. The [exact integer comparison](check_diagonal.py) leaves more than $.04n$ bits. This proof would still work if the **entire** endpoint $v$ were charged in the radical budget with multiplicity. Small endpoint radical is unnecessary.

## What the construction isolates

For a genuine block the two exponents of the outer factor $2^s3^{n-s-\ell}$ sum to $n-\ell$, where $s$ is the starting position. Here the sum is $n-\ell+e$. The extra exponent lets the binary coefficient reach any required odd residue in (1). Original Antihydra fixes $e=0$ throughout. Even a blockwise estimate retaining the exact seed and word coefficients has to distinguish that constraint or a comparably strong restriction. The example does not disprove the original height target.
