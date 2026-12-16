# A phase-independent sufficient condition for Antihydra

**Correction.** Inequality (1) below is false. An [integer certificate](peak.md) proves the logarithm of its left side exceeds 280,333. The conditional implication and the orbit-specific inequality (3) survive. A [replacement filter](filtered.md) addresses the counterexample.

Research draft inspired by the product methods of the [OpenAI Bernoulli convolution preprint](https://github.com/openai/math/blob/main/preprints/Arithmetic-classification-and-non-Pisot-singularity-for-Bernoulli-convolutions-October-3-2026/paper.pdf). The reduction below is elementary. I make no claim of priority.

## A specific probability measure

Put $a=2/3$, $\beta=3/2$. Let $\mu$ be the law of $\sum_{j\ge0}a^j X_j$ with independent digits of probabilities $1/6,2/3,1/6$ on $-1,0,1$. Equivalently each digit is the difference of two independent Bernoulli digits of parameter $(1-1/\sqrt3)/2$. If $D_c$ denotes dilation of a measure by $c$, define
$$
 \nu=\mu^{*864} * \mathop{\ast}_{m=1}^{11}
 (D_{2(1-a^{10m})}\mu)^{*(12-m)} .
$$
The star denotes convolution. Equivalently add 864 independent copies of the series and, for each $m$, another $12-m$ independent copies scaled by $2(1-a^{10m})$. All parameters are rational. With transform convention $\widehat\nu(\xi)=\int\exp(2\pi i\xi x)\,d\nu(x)$, the following single estimate would suffice:
$$
 \boxed{\displaystyle\int_{\mathbb R}(1+\xi^2)^{520}|\widehat\nu(\xi)|^2\,d\xi\le \exp(200000).} \tag{1}
$$
This is a quantitative Sobolev regularity question for a fixed self-similar measure. Neither its definition nor (1) uses a digit of the Antihydra orbit. It is a stronger target than the particular pointwise bounds actually needed. The size 520 comes from the calculations below.

## 1. How a failure forces small squared distances

Write $d_0=7$, $2d_{i+1}=3d_i+w_i$, $w_i=d_i\bmod2$. Let $K=\lim a^i d_i$, $q_i=K\beta^i-d_i=\sum_{h\ge0}a^h w_{i+h}/3$, $s_i=1-2w_i$, $t_i=1-2q_i$, $S=\sum_{i<N}s_i$. For $y_i=K\beta^i/2$ and distance to the nearest integer denoted by $\|\cdot\|$, we have
$$
 s_i=3t_i-2t_{i+1},\qquad |t_i-t_{i+1}|=2\|y_i\|.
$$
Indeed the latter is $|q_i-w_i|$ and $\{y_i\}=(w_i+q_i)/2$ since $0<q_i<1$. Summing the first identity and its square gives
$$
 \sum_{i<N}t_i=S+2(t_N-t_0),\qquad
 \sum_{i<N}t_i^2=N-24\sum_{i<N}\|y_i\|^2+2(t_N^2-t_0^2).
$$
Here $(3u-2v)^2=3u^2-2v^2+6(u-v)^2$.

A second inequality retains information about irregular words. Average 12 translates $t_{i+10r}$, $0\le r<12$, reading the indices cyclically modulo $N$. The squared average, summed in $i$, is at least $(\sum t_i)^2/N$ by Cauchy–Schwarz. Subtracting it from $\sum t_i^2$ gives exactly $1/144$ times the sum over $i$ and all unordered pairs of translates of their squared differences. For a pair of spacing $l=10m$ discard the nonnegative terms wrapping the join after reindexing to the earlier member. The remaining squared differences obey
$$
 (t_{i+l}-t_i)^2=4(q_{i+l}-q_i)^2\ge4\|K(\beta^l-1)\beta^i\|^2.
$$
There are $12-m$ pairs of this spacing. Thus for $N>110$,
$$
 24\sum_{i<N}\|y_i\|^2+
 \frac1{36}\sum_{m=1}^{11}(12-m)\sum_{i<N-10m}
 \|K(\beta^{10m}-1)\beta^i\|^2
 \le N+2(t_N^2-t_0^2)-\frac{(S+2(t_N-t_0))^2}N . \tag{2}
$$
At a [first failure](https://wiki.bbchallenge.org/wiki/Antihydra), $S=(N+2)/3$. Expanding the last square and dropping a nonpositive square term bounds the right side by
$$
 8N/9+2t_N^2-4t_N/3-2t_0^2+4t_0/3-4/9 < 8N/9+1.
$$
Indeed $|t_N|\le1$ and $t_0=15-2K<-0.7$ since $d_9=302$ and $302a^9>7.85$. 

## 2. A genuine characteristic function

Set $\psi(x)=(2+\cos(2\pi x))/3$, $c=2\pi^2/3$, $g(x)=-\ln\psi(x)/c$. Then
$$
 0\le g(x)\le\|x\|^2.
$$
To prove the upper bound let $v=2\pi\|x\|$. On $[0,\pi]$ one has $v(2+\cos v)-3\sin v\ge0$, since its third derivative is $v\sin v\ge0$ and the first three initial values starting with the function vanish. Hence $\sin v/(2+\cos v)\le v/3$. Integrate from zero to $v$.

Write $W_N$ for the left side of (2) with every squared distance replaced by $g$ at the same argument. At first failure,
$$
 W_N<8N/9+1. \tag{3}
$$
This is the directly testable sufficient criterion. The choice of 12 translates at spacing 10 was guided by numerical estimates. The pairing term matters. In the one-million-step check the first sum alone contributed about $0.790N$ to the certified lower bound, below the threshold.

Since $\widehat\mu(x)=\prod_{j\ge0}\psi(a^j x)$ is positive everywhere, reversing the finite products gives the **exact identity**
$$
 \widehat\nu(\xi_N)=C_*\exp(-36c W_N),\qquad \xi_N=K\beta^{N-1}/2,
$$
$$
 C_*=\widehat\mu(aK/2)^{864}\prod_{m=1}^{11}
 \widehat\mu(aK(\beta^{10m}-1))^{12-m}.
$$
For the lagged factors this uses $K(\beta^{10m}-1)\beta^{N-10m-1}=2(1-a^{10m})\xi_N$. In particular, (3) forces a *large* Fourier coefficient with power exponent $32c/\ln\beta=519.28404\ldots$.

## 3. An explicit bound that would eliminate every late failure

In each of the $864+66=930$ factors of $C_*$ take the first 120 digits at cost at most $120\ln3$ in the negative logarithm. All arguments have magnitude at most $8\beta^{110}$. The remaining cost is at most $c(8a^{10})^2/(1-a^2)<1$ by the bound on $g$. Therefore $C_*>\exp(-124000)$.

The logarithm of $\widehat\mu$ is Lipschitz with constant $6\pi$ since $|(\ln\psi)'|\le2\pi$ and $\sum a^j=3$. The logarithm of $\widehat\nu$ consequently has constant below 40000. On $[\xi_N,\xi_N+1/40000]$ the transform is at least $e^{-1}\widehat\nu(\xi_N)$. Also $\xi_N>\beta^N$. If first failure occurs at $N>10^6$, the logarithm of the integral in (1) is greater than
$$
 2(520\ln\beta-32c)N-248000-72c-2-\ln40000>200000,
$$
because $520\ln\beta-32c>0.29$. In fact the lower bound exceeds 330000 at the threshold. This proves the reduction using the finite check below.

## 4. Integer verification

Run `python3 energy_check.py 1000000` with [the script](energy_check.py). It checks the actual balance by iteration as well as a lower bound for $W_N$ for every candidate $N\equiv1\pmod3$. Future tails for $q_i$ use interval bounds and integer outward rounding. For $g$, round the distance down on a grid of mesh $2^{-15}$, then use $333/106<\pi<355/113$, the degree-16 cosine upper polynomial, and the first 20 terms of $-\ln(1-y)$ rounded down. The cosine argument in the numerator uses the lower value for $\pi$, which is safe by monotonicity on $[0,\pi]$. The omitted cosine tail begins negative and decreases in absolute value. The coefficient outside the logarithm uses the upper value for $\pi$.

| $N$ | Lower bound on $W_N/N$ (rounded for display) | Actual balance |
|---:|---:|---:|
|10,000|0.90334518|4,862|
|100,000|0.90820141|50,477|
|1,000,000|0.90720284|498,503|

The last candidate at which this conservative test did not certify survival was 1,717. Direct iteration verified the earlier range. From 10,000 on, the smallest certified value of $(W_N-8N/9-1)/N$ on the checked candidate lengths exceeded 0.01402, attained in the rounded-down calculation at 10,255.

## 5. The limitation

This estimate is substantially stronger than the [uniform logarithmic decay](fourier.md) that we have proved. In fact even some positive uniform power decay for $\nu$ would imply some positive power decay for $\mu$. To see this, let $D=3^{110}$ so that $D$ times each dilation in the construction is an integer. For positive integers $m$, $-\ln\psi(mx)\le3m^2(-\ln\psi(x))$ by $1-\psi(mx)\le m^2(1-\psi(x))$ and $1/3\le\psi\le1$. Hence $\widehat\nu(Dx)\ge\widehat\mu(x)^A$ for a fixed positive constant $A$ obtained by summing the corresponding $3m^2$. This explains why a proof of (1) would have consequences beyond Antihydra. It is not supplied by the cited Bernoulli convolution preprint.

[An independent check](check_symmetric.py) verifies the moment identities and the cyclic difference inequality on 20 examples with rational data. It also compares the two sides of the logarithmic product split numerically on the same inputs, with largest observed absolute residual below $5\cdot10^{-11}$. The script checks the numerical margin for the power exponent using rational bounds for $\pi$ and the positive series for $2\operatorname{atanh}(1/5)=\ln(3/2)$.
