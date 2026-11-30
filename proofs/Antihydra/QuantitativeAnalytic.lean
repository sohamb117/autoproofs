import proofs.Antihydra.QuantitativeRounding
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

namespace Antihydra.QuantitativeAnalytic

private theorem log_nine_le : Real.log 9 ≤ 5/2 := by
  have hp := Real.log_le_log (by norm_num : (0:ℝ)<9)
    (by norm_num : (9:ℝ) ≤ (5/4)^10)
  rw [Real.log_pow] at hp
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)
  linarith

theorem log_max_form {n : ℕ} (hn : 64 ≤ n) :
    Real.log (9*(9:ℝ)^n) ≤ 3*n := by
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  have h := mul_le_mul_of_nonneg_left log_nine_le (Nat.cast_nonneg n)
  have h64 : (64:ℝ) ≤ n := by exact_mod_cast hn
  linarith [log_nine_le]

theorem log_height {n : ℕ} {H : ℝ} (hn : 64 ≤ n)
    (lower : (3/2:ℝ)^n ≤ H) (upper : H ≤ 9*9^n) :
    (n:ℝ) ≤ 3*Real.log H ∧ Real.log H ≤ 3*n := by
  have p : 0 < (3/2:ℝ)^n := by positivity
  have v := Real.log_le_log p lower
  rw [Real.log_pow] at v
  have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3/2)
  norm_num at hlog
  have h := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
  exact ⟨by linarith, (Real.log_le_log (p.trans_le lower) upper).trans (log_max_form hn)⟩

theorem score_range {n : ℕ} (hn : 64 ≤ n) {H q : ℝ}
    (hg : (n:ℝ) ≤ 3*Real.log H)
    (lo : (9*(9:ℝ)^n)⁻¹ ≤ q) (hi : q ≤ 1) :
    -9 ≤ Real.log q / Real.log H ∧ Real.log q / Real.log H ≤ 0 := by
  have h64 : (64:ℝ) ≤ n := by exact_mod_cast hn
  have ph : 0 < Real.log H := by linarith
  have pq : 0 < q := lt_of_lt_of_le (by positivity) lo
  have l := Real.log_le_log (by positivity : (0:ℝ)< (9*9^n:ℝ)⁻¹) lo
  rw [Real.log_inv] at l
  have u := Real.log_le_log pq hi
  rw [Real.log_one] at u
  exact ⟨(le_div_iff₀ ph).2 (by linarith [log_max_form hn]),div_nonpos_of_nonpos_of_nonneg u ph.le⟩

theorem score_sum {d : ℕ} {H : ℝ} (posH : 0 < H) (logPos : 0 < Real.log H)
    (q : QuantitativeRounding.Index d → ℝ) (hq : ∀ i, 0 < q i)
    (saving : (∏ i, q i)^16*H^(16*d+1) ≤ 1) :
    (∑ i, Real.log (q i)/Real.log H) ≤ -(d:ℝ)-1/16 := by
  have prodPos : 0 < ∏ i, q i := Finset.prod_pos (fun i _ => hq i)
  have logprod := Real.log_le_log (mul_pos (pow_pos prodPos 16) (pow_pos posH _)) saving
  rw [Real.log_one,Real.log_mul (pow_pos prodPos _).ne' (pow_pos posH _).ne',
    Real.log_pow,Real.log_pow,Real.log_prod _ q (fun i _ => (hq i).ne')] at logprod
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [←div_eq_mul_inv,div_le_iff₀ logPos]
  push_cast at logprod
  nlinarith only [logprod]

end Antihydra.QuantitativeAnalytic
