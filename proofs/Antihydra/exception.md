# First failures inside a higher abc exception

For any fixed surviving prefix of the orbit of 8 of length at least four, there is a **fixed** number of runs and an infinite family of starts $x=7A+1$ with $A$ odd matching that prefix, such that the first failure words have
$$
 H_*/\operatorname{rad}(6uv)^{1.01}\longrightarrow\infty.
$$
This is unconditional. The prefix here means parity inputs. Matching them is equivalent to $A\equiv1\pmod{2^N}$ for prefix length $N$, by the stepwise parity bijection. Without the prescribed prefix, ten runs suffice. The result shows that even a constant of arbitrary size for each fixed dimension cannot remove all the exceptions from the [run identity](higher_runs.md) on these multipliers.

## Build the switches

Start with $E^a$ and end in $O^d$. Record all switch times relative to the first switch as $0=s_0<\cdots<s_{2j}=B$. Define
$$
 F(z)=\sum_i(-1)^i z^{s_i},\qquad D=3^B F(2/3),\qquad M=2^{B+d}.
$$
The required equation is $3^{a+B}u-D=Mv$, with $x=2^au$. Here $D$ is odd and $0<D\le3^B$ by alternation.

For even $m\ge2$, let $w=z^m$ and take
$$
 T(w)=(1-w+w^2)(1-w^5+w^{10}).
$$
Its ordered exponents are $0,1,2,5,6,7,10,11,12$ with alternating signs. It contains $\Phi_6(w)^2$ because a primitive sixth root stays primitive under fifth powers. With $F=T(z^m)$ and $a=m$ the score in units of $m$ at the switches is
$$
 2,1,3,0,2,1,7,6,8.
$$
Choose $d=8m+1$ for first failure. In particular $n=21m+1$.

For a prescribed prefix, continue to an even input by appending one E if necessary. Record the switches through entry into the current E run, defining $Q(z)$ by the same alternating rule. Now $a=3$ and the number of terms of $Q$ is even. For even $m\ge2N$ put
$$
 F(z)=Q(z)(1+w^3)(1+w^9)+w^{13}T(w).
$$
Both summands contain $\Phi_6(w)^2$. The four translated copies of $Q$ begin at $0,3m,9m,12m$, have width below $m$, and do not overlap. Each ends with a negative coefficient and returns the orbit to E. The intervals between copies stay in E. Thus the first copy survives by hypothesis and the next three start with at least as much score. More explicitly each copy can lose at most $N$ points while the following gap adds at least $2(m-N)$. The gap following the fourth copy alone adds at least $2m-2N$. To see that the tail starts with at least $2m$, already the first gap adds at least $2(3m-N)$ and the next three copies lose at most $3N$ in all. The displayed ten-run scores thus guarantee survival through the last switch. Choose $d$ equal to the score there plus one. The number of runs is $4\#\operatorname{supp}Q+10$, independent of $m$.

## Force an actual orbit and a common square

Put $g=9^m-6^m+4^m$. Clearing denominators gives $g^2\mid D$. Also $g$ is coprime to 42. At 7 the order of $2/3$ is six and its even powers cannot have order six. By CRT choose $1\le h<7M$ satisfying
$$
 3^{a+B}h\equiv D/g^2\pmod M,\qquad 2^ag^2h\equiv1\pmod7.
$$
Set $u=g^2h$. Then $h$ is odd and $v=(3^{a+B}u-D)/M$ is a positive multiple of $g^2$. These congruences suffice for the entire word. Indeed the affine composition with the prescribed digits gives an integer endpoint by the equation. If an earlier prescribed step first gives a half-integer, every subsequent prescribed step doubles its reduced denominator since the multiplier numerator is odd. This is impossible. Each step's integrality forces its prescribed parity. Thus $A=(x-1)/7$ is an odd integer.

The primitive tuple has height $H_*=3^{a+B}u>Mv$. Since both endpoints contain $g^2$,
$$
 \operatorname{rad}(6uv)\le 6uv/g^3 <42H_*/g.
$$
Here $B\le25m$, $a\le m$ for sufficiently large $m$, and $d\le 2(a+B)+1$. Hence $H_*<7\cdot3^{30m}2^{77m+1}<2^{126m}$ for sufficiently large $m$. As $g>6^m$, the quotient is at least $(g/42)^{1.01} H_*^{-0.01}$ and diverges. The bound for the radical uses more than the common divisor alone. It saves three powers of g from the product.

The [integer verifier](check_exception.py) checks every parity and score, the endpoint equation, and a lower bound for the quotient exceeding one on the sampled words. No factoring is required.

## The obstruction already occurs at five runs without the first failure condition

Take $E O^{2m} E^m O^{2m} E$ so $a=c=1$, $B=5m$ and
$$
 F(z)=1-w^2+w^3-w^5=(1-w^2)(1+w^3).
$$
The factor $(1+w)^2$ gives $g=3^m+2^m$ and $g^2\mid D$. Again take even $m$ so $g$ is coprime to 42. Use exactly the same CRT construction with $M=2^{5m+1}$. The last run is now E so the endpoint is $3v$. The same bound $\operatorname{rad}(6uv)<42H_*/g$ applies and $H_*<7\cdot 3^{5m+1}2^{5m+1}(2\cdot 3^m)^2$. Hence the quotient still diverges. This particular word fails early. The ten-run construction is what allows the failure to be placed at the final step.

[Offset switches](eight_runs.md) reduce the ten-run obstruction to six runs and prove minimality within the stated cyclotomic construction.
