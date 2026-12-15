Signed-energy contraction — DEAD. For v = 2420 T c and (x,y) = (c[2j],c[2j−1]), (v[3j−1],v[3j],v[3j+1]) = (2000y,2662x+35y,−242x+385y).
Exact counterexamples at F=52, K=17 (a₀, word, rounded mean E) — (1777736695014670, (100)^17 0, 0.250135210), (3013646042398720, 1^17 0^35, 0.215925807), (2207720564326408, 111011101010001110010101011001 0^22, 0.212659104).
After shifting to the least exponent, the recurrence sees only the parity word. All three means exceed 209271/1497679, including the word sharing seed 8’s first 30 digits.
Full principal-part divisibility under the Hecke iteration — DEAD. Start R₀=t⁷ with t=q⁻¹∏(1+qᵐ)⁻²⁴ and set Rₙ₊₁=U₂((1+8t)(V₃+3U₃)Rₙ).
Exact counterexample for seed 8 at n=14 — [q⁻²⁴³]R₁₄ ≡ 8192 (mod 16384), with top pole order 2295.
The lower poles from the product and degree-three trace have their own divisibility behavior. This coefficient has valuation 13 where the proposed bound needs 14.
Injecting terminal powers using their initial exponent and only the hit trits — DEAD.
Seed 8 at F=13, H=1530 — j=0 and j=1 both have initial exponent 0 and all hit trits 0.
The trit 2 distinguishing these powers is at i=12, where y₁₂=1020 is even and the projection omits it.
Uniform unit bound on the adjacent-position product on the shrinking real interval — DEAD. Use the mask (1,4,4,1) and G(t)=∏(1−t B_m/A_m) from seeds X⁷ and X⁶ on y_F ≤ m < 8(3/2)^F.
Exact finite witness for seed 8 at F=13 — max{|G((4+i)49¹³/(8·2ʲ·50¹³))| : 0≤i≤3, 0≤j≤7} exceeds 1 (sample log₂ maximum 2.751; work/product_interval.py).
The factors past their real zeros can outweigh the contracting factors even inside the prescribed height cutoff.
Absolute coefficient at degree 2^F after conjugating t -> t^(2/3) by the differential primitive — DEAD.
Exact witnesses (seed, F, bit) — (8,4,1) with positive credit, (6,4,0) and (30,10,0) at first failure.
Over F₂, t^(2/3) is the square of the cube-root substitution, so its conjugate can already contribute at degree 2^F.
Detecting the exact endpoint from reciprocity of the binary digit quotient — DEAD.
Seed 6 at F=4 has L=8, free positions 0,1,2 after the initial hit, and quotient 1, which is reciprocal although the endpoint modulo L is 5.
The free positions fill the entire period, so reversal preserves the coefficient list for more than one reflection center.
A strict lower bound above 1/(2·8^K) for the normalized translation volume from the reduced initial height d₀=11 and determinant-one chain alone — DEAD.
Seed 30, F=10, u=1001100000 has gaps (3,1,6), p₀=8 and d₀=(3·29+1)/8=11. The translation volume is 1/128 and dividing by p₀ gives 1/1024=1/(2·8³).
Removing the first dyadic factor identifies 88/8 with 22/2. The reduced height alone loses the original seed and the associated difference in credit.
Summing the triangular area corrections only over even intermediate slopes — DEAD.
Seed 6, F=4, address 14 in work/area_tents.py gives area 773 and fractional area 1545/2. The proposed sum is 3/2, whereas the difference is 1/2.
An earlier unsplit cell spans several binary addresses. A subsequent odd split can move an entire address block into one half, contributing an additional signed displacement.
Uniform radial estimate for the corrected ramified polynomial in work/ramified_root.py — DEAD.
Exact counterexample to the claimed numerical inequality for all F ≥ 14 at F=14 — 16/19 + 58(2/3)^14 > 1, since 19·58·2^14 = 18055168 > 3·3^14 = 14348907.
The low-degree correction contributes more than the available margin 3/19 at this index.
Separating adjacent reversed partition polynomials by nonvanishing at −1 — DEAD.
Seed 8 at F=13 gives Q₁₅₃₀(−1)=Q₁₅₂₉(−1)=0. Seed 6 at F=4 gives Q₂₇(−1)=Q₂₆(−1)=0.
In Qₘ(−1)=∑_{j≤⌊2m/3⌋}(−1)ʲQⱼ(−1), Q₀=Q₁=1 cancel and all m≥2 vanish by induction.
Excluding all nonzero integer chains in the open boxes |ℓ_j| < (3y_{s_j}+1)/8 — DEAD.
At seed 8 and F=400 the weighted count is 10103338816571009299365638993973626778933698776942120850727870069787/10103337350146631399703853181938187147708579979353155868873456087872 > 1.
The congruences 3ℓ_j ≡ ℓ_{j+1} mod z_j allow nonzero chains returning to the terminal zero even with the exact initial divisibility by 13.
Uniform |R_k| < 8^k for the inverse cubic power sums — DEAD.
Seed 8 at k=2 gives R₂=(4161−1)/64=65 > 64 in work/cubic_trace.py.
The X^5 coefficient extraction from W(X)^(−2) times (3/2)/(1−3X/2) includes the terms before the first late hit, and the exact dyadic subtraction leaves 65.
Extra binary digit-sum penalty in the dyadic tiling norm — DEAD.
Seed 8 at F=2, q=4, the monomial X₂ X₃² of moment 8 has coefficient −4 in the four-root norm, of valuation 2 instead of 3.
Three selected entries leave one unused slot. The valuation of the multinomial with this empty slot is lower than the proposed bound by one.
Recounting 2^(F−K) by endpoint weights, subset decompositions, filled gaps, projected shifts or root-of-unity ranks — RETIRED as one approach.
At a₀=30, F=10, u=1001100000 the count is 128, the complementary count is 8 and the two generators fill 136 gaps. The ranks are 128 and 8.
All these quantities follow from F and K. Replacing one with another supplies no independent inequality. Do not repeat these computations or any equivalent reformulation.
The 1/128 comparison using only the four-step endpoint in remainder_product.py — DEAD.
At b=8/19, a=log(3/2), D=b log(1+b)−(1+b)log b and r=19/9, log(18/19)−a/2+D+(log r+D−a)^2/(2a) < 4.764 < 7 log 2.
Even before subtracting the starting potential, the endpoint estimate fails the proposed numerical inequality. No cutoff or constant adjustment.
