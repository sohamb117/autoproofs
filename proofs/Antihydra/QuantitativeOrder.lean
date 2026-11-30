import proofs.Antihydra.QuantitativeArithmetic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases

namespace Antihydra.QuantitativeOrder

open QuantitativeArithmetic QuantitativeWindows

/-- Increasing normalized coordinates use decreasing time at infinity and two,
    and increasing time at three. The permutation is fixed for each dimension. -/
def order (r : ℕ) (v : Fin 3) : Equiv.Perm (Fin r) :=
  if v = 2 then Equiv.refl _ else Fin.revPerm

private theorem weight_antitone {n a b : ℕ} (hab : a ≤ b) (hb : b < 2*n) :
    weight n b ≤ weight n a := by
  have he : a+(b-a) = b := by omega
  have h := weight_shift (n := n) (a := a) (d := b-a) (by omega)
  rw [he] at h
  apply le_of_mul_le_mul_left (a := 2^(b-a)) _ (by positivity)
  calc 2^(b-a)*weight n b ≤ 3^(b-a)*weight n b :=
         Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
       _ = 2^(b-a)*weight n a := h

/-- The same permutation works simultaneously for every window of a given dimension. -/
theorem ratio_ordered (n : ℕ) (v : Fin 3) :
    Monotone (fun i => ratio n v ((order _ v i).succ)) := by
  intro i j hij
  have ht := (time_increasing n).monotone hij
  have hr := (time_increasing n).monotone (Fin.rev_le_rev.mpr hij)
  fin_cases v
  · change (weight n (time n i.rev) : ℚ)/firstCoordinate n ≤
        (weight n (time n j.rev) : ℚ)/firstCoordinate n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast weight_antitone hr (time_mem n i.rev).2
  · change padicNorm 2 (weight n (time n i.rev))/localMax 2 n ≤
        padicNorm 2 (weight n (time n j.rev))/localMax 2 n
    rw [pure_two,pure_two]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr) (localMax_pos 2 n).le
  · change padicNorm 3 (weight n (time n i))/localMax 3 n ≤
        padicNorm 3 (weight n (time n j))/localMax 3 n
    rw [pure_three,pure_three]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left ht _))
      (localMax_pos 3 n).le

private theorem tail_pos (n : ℕ) (v : Fin 3) (i : Fin (offsets n).card) :
    0 < ratio n v i.succ := by
  fin_cases v
  · change 0 < (coordinate n i.succ : ℚ)/firstCoordinate n
    exact div_pos (by exact_mod_cast coordinate_pos n i.succ) (by exact_mod_cast first_pos n)
  · change 0 < padicNorm 2 (weight n (time n i))/localMax 2 n
    rw [pure_two]
    exact div_pos (by positivity) (localMax_pos 2 n)
  · change 0 < padicNorm 3 (weight n (time n i))/localMax 3 n
    rw [pure_three]
    exact div_pos (by positivity) (localMax_pos 3 n)

/-- The normalized logarithmic exponents are increasing in the same fixed order. -/
theorem score_ordered (n : ℕ) (v : Fin 3) :
    Monotone (fun i => Real.log (ratio n v ((order _ v i).succ) : ℝ) /
      Real.log (QuantitativeArithmetic.height n : ℝ)) := by
  intro i j hij
  have hH : (1:ℚ) ≤ QuantitativeArithmetic.height n := by
    have low := height_lower n i
    have hpow : (1:ℚ) ≤ (3/2:ℚ)^n := one_le_pow₀ (by norm_num)
    linarith
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast tail_pos n v (order _ v i))
      (by exact_mod_cast ratio_ordered n v hij)) (Real.log_nonneg (by exact_mod_cast hH))

#print axioms score_ordered

end Antihydra.QuantitativeOrder
