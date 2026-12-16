# A stopped cubic bound with seven eighths of the input fixed

This addresses the counterexample in [cubic_mimic.md](cubic_mimic.md). The bound is unconditional over residues. Its prime interpretation assumes [the reported Dirichlet GRH](https://raw.githubusercontent.com/openai/math/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L140-L196) via the [earlier comparison](endpoint_mass.md). I have not independently audited its formalization.

## Restriction and statement

At $N=3k+1$, use the terminal sum cells from [pressure.md](pressure.md) for target $x=d+1$, so the initial sum is $1-d$, in particular $-6$ for $d=7$. Determine the ternary digits $c_i$ from the terminal sum as in [endpoint_mass.md](endpoint_mass.md). Retain only cells for which
$$
 A_j=\sum_{i<j}(2-3c_i)\ge0\quad(0\le j<N),\qquad A_N=-1.
$$
These cells meet the old combined count cutoff with equality. The sign convention is the true walk's convention on an overlap-free path. Write $W_N(d)$ for the sum of cubes of retained residue masses and $W_N^*(d)$ for primes. A first failure at $N$ gives $W_N(d)\ge1$ via the path with no digit 2. Hence proving $W_N^*(7)<1/2$ for every $N\ge10^6$ in this progression would suffice under the stated hypothesis. This does not require the inequality at any other input.

For **any** odd class modulo $2^L$, $1\le L\le7N/8$, take $d$ uniform over its lifts modulo $2^N$. Then
$$
 \boxed{\mathbb E W_N(d)<2^{-N/48000}.}
$$
In particular, outside a fraction at most $4\cdot 2^{-N/48000}$, we have $W_N(d)<1/4$, hence $W_N^*(d)<1/2$ for $N\ge10^6$. The prime comparison applies since retaining cells is a projection and cannot increase the norm of the error. The constructed paths in the million-step example are excluded since they have $A_{881001}<0$. This does not bound all other paths for that example.

## Normalizing by the number of odd inputs

Use the signed recurrence $D_0=d$, $2D_{i+1}=3D_i+s_i$, $s_i=1-c_i$. Even inputs use 0, odd inputs use $\pm1$, with the initial digit forced to $+1$. Each minus has mass factor $q=1/64$ in the cubic sum. A length-$L$ prefix with $b$ odd inputs and $j$ minuses has
$$
 A_L=3(b-2j)-L .
$$
Run the recurrence choosing minus with probability $p=.015878$ independently at each odd input, **allowing** the initial minus for this probability comparison. A specific allowed prefix has probability $P=p^j(1-p)^{b-j}$. Since $p(1-p)>q$,
$$
 q^j\le P(1-p)^{-(L+A_L)/3}.
$$
The identity uses the number of branching opportunities, including those at which the true path continued without a minus. The prefix probabilities sum to at most one.

## Averaging the remaining bits

The prefix tree is identical throughout the prescribed class. For each prefix path separately $D_L$ is uniform modulo $2^{N-L}$, because changing $d$ by $2^L u$ changes this state by $3^L u$. Write $h=N-L$. A suffix ending at balance $-1$ has ternary digit sum $(2h+A_L+1)/3$. With $v=9/5$, bound its indicator by $v$ raised to the actual sum less this required sum. Drop the intermediate restrictions on that suffix. The resulting weighted sum has mean at most
$$
 v^{-(A_L+1)/3}\rho^{h/3},\qquad
 \rho=\frac{((1+v+qv^2)/2)^3}{v^2}.
$$
Indeed at a fresh uniform bit the total weighted row is either $v$ or $1+qv^2$. After either choice the remaining high part is uniform. Linearity suffices, as different branches need no independence.

Since $A_L\ge0$ and $v(1-p)>1$, multiplying the two estimates and summing over allowed prefixes gives
$$
 (\mathbb E W_N)^3\le v^{-1}(1-p)^{-L}\rho^{N-L}
 \le v^{-1}\left(\rho/(1-p)^7\right)^{N/8}.
$$
The [rational checker](check_stopped_pressure.py) verifies $\rho/(1-p)^7<.99964$ and $.99964^{2000}<1/2$. It also exhausts all odd targets and checks the first inequality for every prefix length $1\le L<N$ at $N=4,7,10,13$.

The estimate leaves a specific difficulty. Even at $L=\lfloor7N/8\rfloor$ the number of possible exceptional lifts grows exponentially. The estimate alone gives no exclusion for the lift with all remaining bits zero.
