# A simultaneous restriction inside the interval predicted by a degree-ten formula

Research derivation, conditional on [Theorem A of the December Vojta manuscript](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L239-L251). I have not audited that theorem. The input specific to degree ten is the [rational approximation bound (4)](ratio_exclusion.md). The argument uses the [algebraic-limit exclusion](surface.md), based on the classical p-adic Subspace Theorem.

Write $a=2/3$, $b=\log_2 3$, $\alpha=b-1$, $d_0=7$, $2d_{l+1}=3d_l+w_l$, $w_l=d_l\bmod2$, $U_l=a^l d_l$. A cut is a positive index $l$ with $w_l=1$. Write $L_l=1+\max\{k<l:w_k=1\}$ and $\rho(z)=\prod_{p>3,\ p\mid z}p$. Define the loss
$$
 E(l)=b(l-L_l)+\log_2\frac{d_l/3^{l-L_l}}{\rho(d_l)}
      =\log_2\frac{d_l}{\rho(d_l)}.
$$
It charges a preceding zero run and repeated prime factors of the remaining integer.

Consider an event at cuts $i<j$ and endpoint $N>j$ with
$$
 X=U_i,\quad Y=U_j,\quad Z=U_N=F(X,Y),\qquad
 F(X,Y)=X t^8(36-63t+28t^2),\quad t=Y/X.
$$
Use separated cuts, meaning $i,j-i\to\infty$ in all asymptotic statements. Equivalently the finitely many small gap cases may be discarded by requiring a sufficiently large fixed lower bound on $\min(i,j-i)$. Put $n_*=v_2(Z)$, so $U_{n_*}=Z$. The real and 2-adic bounds give $j=3i+O(1)$ and $n_*=4j-3i+2=17i+O(1)$.

**Claim.** For each fixed $m\ge1$ and $\epsilon>0$, choose any $m$ additional cuts $l_1,\ldots,l_m<n_*$. Then
$$
 \sum_{h=1}^m E(l_h)\le (4b-6+\epsilon)i \tag{1}
$$
unless $(i,l_1,\ldots,l_m)$ belongs to one of finitely many fixed proper affine hyperplanes with integral coefficients. The list and the threshold depend on $m,\epsilon$. In particular $4b-6=0.3398500\ldots$. The statement can have vacuous instances on these hyperplanes, such as repeating a cut. The list is not computed.

**Consequence for two events.** For any fixed $0<\eta<1$, two events beginning at $i<k\le(17-\eta)i$ must satisfy
$$
 A k-B i=C
$$
for one of finitely many fixed triples of integers with $A,B>0$. In particular the number of different later starting positions in that interval is bounded independently of $i$. One can take $\eta=1$ for the range through $16i$ by the same proof. This allows a sequence of isolated events.

## 1. Using the predicted endpoint at the real place

Write $I=L_i$, $J=L_j$, $K=L_N$, using the definition of $L$ also for a noncut endpoint. Fix $m$ and suppose (1) fails along samples where the minimum separation of dot products with $(i,l_1,\ldots,l_m)$ tends to infinity for every fixed bounded list of distinct nonnegative exponent vectors. If no finite list of hyperplanes suffices, such a sequence follows by successively excluding all integer equations up to a growing coefficient and constant bound.

We need genericity of $(X,Y,W_1,\ldots,W_m)$ where $W_h=U_{l_h}$. The real limit $\kappa=\lim U_l$ must be transcendental on the hypothesis of infinitely many separated events. Otherwise the algebraic-limit case of [the surface argument, section 3](surface.md) excludes the fixed rational graph, since we can take the endpoint $n_*$ and $i/n_*\to1/17$.

Use rational coordinates
$$
 X,\quad B=Y-X,\quad V_h=W_h-F(X,Y).
$$
The change is birational. For a nonzero polynomial in the original variables, substitution and clearing powers of $X$ yields a nonzero polynomial in these coordinates. Expand it in the last $m+1$ variables with coefficients polynomial in $X$. Every nonzero coefficient tends to a nonzero number. The real bounds are
$$
 a^i/3\le B\le a^i,\qquad a^{l_h}/3\le |V_h|\le a^{l_h}.
$$
These follow by summing the discounted bits from a one to any later position, here $n_*$ for the $V_h$. The smallest dot product thus gives a uniquely dominant term. This proves eventual avoidance of each proper fixed closed subset, including ones on a birational model by restriction to a dense open. In particular, an arbitrary extra cut early in the predicted interval has the same exponential accuracy relative to the rational expression $F$ as it has relative to $\kappa$.

## 2. Differential estimate

Use the rational top form
$$
 \omega=dX\wedge dY\wedge\bigwedge_h dW_h
       =dX\wedge dB\wedge\bigwedge_h dV_h .
$$
Resolve the coordinate maps to projective lines and use reduced normal crossings boundary containing the zeros and poles of $X,Y,W_h,B,V_h$. Apply Vojta on this fixed model. Ample heights are $O_m(i)$ since all sampled times are bounded by $17i+O(1)$ and the inverse rational map is fixed. Thus the log canonical height, evaluated by summing the negative local logs of the norm of $\omega$, minus the truncated count away from fixed bad places, is at most $o(i)$. The justification for these local norm bounds is as in [the surface calculation](surface.md). Products of logarithmic differentials of the displayed functions extend as log sections and have integral norms at good places.

At 2, 3 and infinity use the original, original and changed coordinates respectively. Their combined lower contribution up to a bounded constant is
$$
 i+j-b(I+J)+\alpha i+\sum_h b(l_h-L_{l_h}).
$$
In particular the archimedean contribution of the extra coordinates is $\alpha\sum_h l_h$. Using differences only between the observed cuts without the predicted endpoint could lose the contribution of the last one.

For a prime $p>3$ let $x=v_p(X)$, $y=v_p(Y)$, $e=(x-y)_+$. All are nonnegative. If $e>0$, the unique leading term of $F$ gives $x\ge10e-v_p(28)$. This holds also at 7 because the next coefficient is divisible by 7. Thus $y\ge9e-v_p(28)$. If $x>0$ then $y>0$ even when $e=0$. At good primes the original coordinate wedge yields the sum of coordinate valuations, less at most a single unit for the truncated count. When no coordinate vanishes the ordinary differential already pays the count since the coordinate maps are integral near the reduction. Therefore the net lower bound in units of $\log_2 p$ is
$$
 x+8e-v_p(28)+\sum_h(v_p(W_h)-1)_+.
$$
At fixed bad primes other than 2 and 3 the same lower bound holds up to bounded errors without truncation.

Put $\delta=\sum_{p>3}e\log_2p$. Summing the $x$ term gives $bI-i+O(1)$ and summing each repeated-factor term gives $E(l_h)-b(l_h-L_{l_h})$. Combining the three main places and all finite corrections yields
$$
 \sum_h E(l_h)\le bJ-j-\alpha i-8\delta+o(i). \tag{2}
$$

## 3. Optimizing the remaining allowance

Set $x_0=b(i-I)$ and $r=n_*-K$. From $K=I+10(J-I)$ and $n_*=i+8(j-i)+2$ we have
$$
 bJ-j-\alpha i=(.8b-1)(j-i)-.9 x_0+b(2-r)/10.
$$
By [the degree-ten restriction](ratio_exclusion.md),
$$
 x_0+20\delta\ge (10-6b)i+br-o(i).
$$
Since $.9x_0+8\delta=.4(x_0+20\delta)+.5x_0$, (2) implies the slightly stronger bound
$$
 \sum_h E(l_h)+.5x_0+.5br\le(4b-6)i+o(i).
$$
This contradicts the violating sequence and proves (1).

## 4. Repeat events

Apply (1) with $m=1$ and tolerance $10^{-4}$. At a second event starting at $k$ write $j'$ for its middle cut. If $i<k\le5i$, then $j'=3k+O(1)<n_*$. The exact degree-ten identity gives $L_{j'}\le2.6k+O(1)$ since $L_k\le k$. Consequently
$$
 E(j')\ge b(j'-L_{j'})\ge .4bk-O(1)>.34i.
$$
So $(i,j')$ must lie on the finite list. Substituting $j'=3k+O(1)$ gives a finite list for $(i,k)$ since the offset is an integer in a fixed bounded interval. For $5i<k\le(17-\eta)i$ take the cut $k<n_*$ itself. The [degree-ten radical loss](ratio_exclusion.md) gives $E(k)>.22k>.34i$. Again the exception forces a listed relation. Equations with a zero coefficient or with same-sign nonzero coefficients cannot hold for arbitrarily large positive comparable indices, proving the consequence.

There is a separate elementary spacing check. Two such events with the same middle cut $j$ have the same $X$ eventually. Indeed $F(X,Y)$ is strictly decreasing in $X$ for fixed $Y$ near the sample with $Y>X$, and the separation in the predictions for distinct $i$ is of order at least $a^j$, by the cubic order of $g(t)-1$ and $U_{i'}-U_i\ge a^i/3$ for $i'>i$. Both predictions are within $O(a^{17i})$ of $\kappa$ if the same $j$ occurs, impossible. Distinct ordered middle cuts $j<j'$ imply $L_{j'}\ge j+1$ and hence $k\ge (15/13)i-O(1)$. Thus bounded counts alone already follow from spacing. The new restriction is membership on a finite list of exact affine lines, and the simultaneous estimate for additional prime losses.

[Finite checker](check_prediction_budget.py) verifies 357 local pole valuations, 9,468 ordered orbit pairs and 28,800 budget identities. These arithmetic checks do not test the geometric theorem, nor do they demonstrate that an event occurs or cannot occur.

## 5. The same margin controls arbitrary fixed polynomial formulas

Let $F(X,Y)=X f(Y/X)$ for a fixed rational-coefficient polynomial with $f(0)=0$ and degree $H\ge2$. Put $m_0=\operatorname{ord}_0 f$. Suppose $g(T)=f(T)/T$ has $g(1)=1$ and $s=\operatorname{ord}_1(g-1)\ge2$. Use the same separated event setup and fixed number of additional cuts. Define
$$
 c=(b m_0/H-1)(s-1),\qquad
 \gamma=(s-1)(1-bm_0/H)+\alpha(1-2/H).
$$
The general bound, up to $\epsilon i$ off finitely many hyperplanes, is
$$
 \boxed{\sum_h E(l_h)+\tfrac12 b(i-I)+\tfrac12 br\le -H\gamma i/2+\epsilon i.}
$$
Here $n_*=i+m_0(j-i)+O_f(1)$, $r=n_*-K$ and $j=si+O_f(1)$. In the algebraic-limit case take endpoint $n_*$ in the proof from section 1. Its ratio $i/n_*$ tends to at most $1/2$, so the same exclusion applies. At a finite pole of $t$, integrality of $X f(t)$ gives $x\ge H e$ outside fixed bad primes and $x\ge H e-O_f(1)$ at bad primes. Thus the finite gain is at least $x+(H-2)e$ after truncation, up to fixed local errors, by the proof in section 2. The exact leading exponents at 2 and 3 differ from the pure powers by fixed constants. As a result
$$
 \sum_h E(l_h)\le ci-(H-1)x_0/H-(H-2)\delta-br/H+o(i).
$$
The Subspace Theorem estimate $\log_2\Pi\ge-o(i)$ from the [ratio argument](ratio_exclusion.md), applied before bounding $I$, yields $x_0+2H\delta\ge H(\alpha-c)i+br-o(i)$. Substitution gives the boxed formula.

Put $M=-H\gamma/2$. Direct rearrangement gives $H\delta\ge (\alpha-M)i+br/2-x_0/2-o(i)$. The boxed bound with no additional cuts implies $H\delta\ge(\alpha-2M)i+br-o(i)$. The same proof permits no additional cuts, since pair escape already gives genericity in dimension two. When $0<M<\alpha/2$, this forces a large $H$th power divisor of $d_i$ up to fixed factors. For example $(H,s,m_0)=(36,3,29)$ gives $M=12b-19=0.01955\ldots$. At those parameters $36\delta\ge .545i-o(i)$ and $Q^{36}$ divides $d_i$ times a fixed integer, by the local pole calculation, with $Q$ the part of the denominator of $t$ away from 2 and 3. No occurrence with these parameters is assumed.
