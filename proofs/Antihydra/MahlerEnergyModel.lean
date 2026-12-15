import proofs.Antihydra.MahlerEnergyDigits

namespace Antihydra.MahlerOrbit

open Finset

/-- Integer weight of one centered bit in the short convolution. -/
def tap (j : ℕ) : ℤ := if j < 24 then (2:ℤ)^j*3^(23-j) else 0

/-- Lag-six pair of the two geometric filters. -/
def pairTap (j : ℕ) : ℤ := tap j + if 6 ≤ j then tap (j-6) else 0

theorem word_expansion (n : ℕ) :
    numerator 24 n + numerator 24 (n+6) =
      ∑ j ∈ range 30, pairTap j * signDigit (n+j) := by
  norm_num [sum_range_succ,numerator,pairTap,tap,Nat.add_assoc]
  ring

private theorem pairTap_nonneg (j : ℕ) : 0 ≤ pairTap j := by
  have hp (k : ℕ) : 0 ≤ tap k := by unfold tap; split <;> positivity
  unfold pairTap
  split <;> linarith [hp j,hp (j-6)]

/-- Empirical signed-bit correlation, with the range of n held fixed. -/
def bitCorrelation (N j k : ℕ) : ℤ :=
  ∑ n ∈ range N, signDigit (n+j)*signDigit (n+k)

private theorem bit_sq (n : ℕ) : signDigit n*signDigit n = 1 := by
  rcases Nat.mod_two_eq_zero_or_one (height n 8) with h | h <;> norm_num [signDigit,p,h]

theorem correlation_diag (N j : ℕ) : bitCorrelation N j j = N := by
  simp [bitCorrelation,bit_sq]

/-- Exact finite quadratic form in the length-thirty windows' autocorrelations. -/
theorem energy_correlation (N : ℕ) : digitEnergy N 6 24 =
    ∑ j ∈ range 30, ∑ k ∈ range 30, pairTap j * pairTap k * bitCorrelation N j k := by
  simp only [digitEnergy,word_expansion,pow_two,sum_mul,mul_sum,bitCorrelation]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  ring

/-- Strict sufficient bound on the scaled sum, computed on thirty fixed
    weights. The diagonal is 1 and the off-diagonal cap is 1/1000. -/
private theorem coefficient_check :
    5 * (∑ j ∈ range 30, ∑ k ∈ range 30,
      pairTap j*pairTap k*(if j=k then 1000 else 1))
    ≤ (549:ℤ)*4*3^48 := by decide +kernel

/-- Exact fair independent-bit value of the normalized length-thirty score
    for comparison. It also applies whenever all off-diagonal correlations vanish. -/
theorem diagonal_score :
    1087*4*3^48 < (10000:ℤ)*(∑ j ∈ range 30, pairTap j^2) ∧
    10000*(∑ j ∈ range 30, pairTap j^2) < 1088*4*3^48 := by decide +kernel

theorem word_bound_of_correlations {N : ℕ}
    (bound : ∀ j < 30, ∀ k < 30, j ≠ k → 1000 * bitCorrelation N j k ≤ N) :
    5000*digitEnergy N 6 24 ≤ 549*4*3^48*(N:ℤ) := by
  have step (j k : ℕ) (hj : j < 30) (hk : k < 30) :
      1000*(pairTap j*pairTap k*bitCorrelation N j k) ≤
        (pairTap j*pairTap k*(if j=k then 1000 else 1))*(N:ℤ) := by
    by_cases hjk : j=k
    · subst k
      simp [correlation_diag]
      ring_nf
      exact le_rfl
    · simp only [if_neg hjk,mul_one]
      have coef := mul_nonneg (pairTap_nonneg j) (pairTap_nonneg k)
      nlinarith only [mul_le_mul_of_nonneg_left (bound j hj k hk hjk) coef]
  have total := sum_le_sum fun j (hj : j ∈ range 30) =>
    sum_le_sum fun k (hk : k ∈ range 30) => step j k (mem_range.mp hj) (mem_range.mp hk)
  simp only [←mul_sum,←sum_mul,←energy_correlation] at total
  have final := mul_le_mul_of_nonneg_right coefficient_check (Int.natCast_nonneg N)
  linarith

#print axioms word_bound_of_correlations

end Antihydra.MahlerOrbit
