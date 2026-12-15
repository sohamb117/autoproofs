import proofs.Antihydra.QuantitativeArithmetic

namespace Antihydra.ClusterGrowth

/-- Elementary uniform decay of a constant times a geometric sequence. -/
private theorem decay {r C : ℚ} (h0 : 0 ≤ r) (h1 : r < 1) (hC : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, C*r^n < 1 := by
  obtain ⟨N,h⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hC) h1
  refine ⟨N,fun n hn => ?_⟩
  have small := (pow_le_pow_of_le_one h0 h1.le hn).trans_lt h
  calc C*r^n < C*C⁻¹ := mul_lt_mul_of_pos_left small hC
       _ = 1 := mul_inv_cancel₀ hC.ne'

private theorem ratio_pow {p q n s : ℕ} (h : q*s ≤ p*n) :
    ((3:ℚ)^s/2^n)^q ≤ ((3:ℚ)^p/2^q)^n := by
  simp only [div_pow,←pow_mul]
  rw [Nat.mul_comm n q,Nat.mul_comm s q]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)

/-- Below any rational slope p/q < log_3 2, a fixed reciprocal exponent
    suffices uniformly for all clusters in a prefix with total span s. -/
theorem saving {p q : ℕ} (hq : 0 < q) (slope : (3:ℕ)^p < 2^q) (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℕ, q*s ≤ p*n →
      ((7*3^k:ℚ)*(3^s/2^n))^m*(6*3^n) ≤ 1 := by
  let r : ℚ := 3^p/2^q
  have hr : r < 1 := (div_lt_one (by positivity)).2 (by exact_mod_cast slope)
  have rp : 0 < r := by dsimp [r]; positivity
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show (0:ℚ)<1/3 by norm_num) hr
  have jp : 0 < j := by
    by_contra! h
    have hz : j = 0 := by omega
    rw [hz,pow_zero] at hj
    norm_num at hj
  have rc : 3*r^j < 1 := by linarith
  let C : ℚ := (7*3^k)^(q*j)*6
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨N,hN⟩ := decay (by positivity : 0 ≤ 3*r^j) rc hC
  refine ⟨q*j,Nat.mul_pos hq jp,N,?_⟩
  intro n hn s hs
  have z : ((3:ℚ)^s/2^n)^q ≤ r^n := ratio_pow hs
  calc
    ((7*3^k:ℚ)*(3^s/2^n))^(q*j)*(6*3^n) =
        C * (3^n * (((3:ℚ)^s/2^n)^q)^j) := by simp only [C,mul_pow,pow_mul]; ring
    _ ≤ C*(3^n*(r^n)^j) := by gcongr
    _ = C*(3*r^j)^n := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm n j]
    _ ≤ 1 := (hN n hn).le

/-- A bounded multiplier cannot compensate for a span smaller than the
    same threshold at arbitrarily large prefix lengths. -/
theorem last_barrier {p q : ℕ} (slope : (3:ℕ)^p < 2^q) (D : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℕ, q*s ≤ p*n → ¬ 2^n ≤ D*3^s := by
  let r : ℚ := 3^p/2^q
  have hr : r < 1 := (div_lt_one (by positivity)).2 (by exact_mod_cast slope)
  have rp : 0 ≤ r := by dsimp [r]; positivity
  obtain ⟨N,hN⟩ := decay rp hr (show (0:ℚ) < ((D:ℚ)+1)^q by positivity)
  refine ⟨N,?_⟩
  intro n hn s hs hbad
  have h : (2:ℚ)^n ≤ (D:ℚ)*3^s := by exact_mod_cast hbad
  have lo : (1:ℚ) ≤ ((D:ℚ)+1)*(3^s/2^n) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [show (0:ℚ) ≤ 3^s by positivity]
  have l := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤1) lo q
  rw [one_pow,mul_pow] at l
  have upper : ((D:ℚ)+1)^q*((3:ℚ)^s/2^n)^q ≤ ((D:ℚ)+1)^q*r^n :=
    mul_le_mul_of_nonneg_left (ratio_pow hs) (by positivity)
  exact (not_lt_of_ge (l.trans upper)) (hN n hn)

#print axioms saving
#print axioms last_barrier

end Antihydra.ClusterGrowth
