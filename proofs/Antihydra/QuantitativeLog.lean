import proofs.Antihydra.QuantitativeArithmetic
import proofs.Antihydra.QuantitativeAnalytic

namespace Antihydra.QuantitativeLog

open QuantitativeArithmetic QuantitativeWindows QuantitativeAnalytic

noncomputable def score (n : ℕ) (i : QuantitativeRounding.Index ((offsets n).card + 1)) : ℝ :=
  Real.log (ratio n i.1 i.2 : ℝ) / Real.log (QuantitativeArithmetic.height n : ℝ)

theorem windowCard (j : ℕ) : (offsets (2^j)).card = windowCount j := by
  rw [windowCount,pow_succ,Nat.mul_two,OrbitWindow.evens_window_card]
  simp [offsets]

theorem logHeightBounds {n : ℕ} (hn : 64 ≤ n) (hr : 0 < (offsets n).card) :
    (n:ℝ) ≤ 3*Real.log (QuantitativeArithmetic.height n : ℝ) ∧
    Real.log (QuantitativeArithmetic.height n : ℝ) ≤ 3*n := by
  have a : 21*(3/2:ℝ)^n ≤ (QuantitativeArithmetic.height n : ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).2 (height_lower n ⟨0,hr⟩)
    push_cast at h
    exact h
  have b : (QuantitativeArithmetic.height n : ℝ) ≤ (firstCoordinate n : ℝ) := by
    exact_mod_cast height_le n
  have c : (firstCoordinate n : ℝ) ≤ 8*9^n := by
    exact_mod_cast (OrbitWindow.window_first_coordinate n).2.1
  apply log_height hn
  · linarith only [a,show (0:ℝ) ≤ (3/2:ℝ)^n by positivity]
  · linarith only [b,c,show (0:ℝ) ≤ (9:ℝ)^n by positivity]

theorem scoreBounds {n : ℕ} (hn : 64 ≤ n) (hr : 0 < (offsets n).card)
    (i : QuantitativeRounding.Index ((offsets n).card+1)) :
    -9 ≤ score n i ∧ score n i ≤ 0 := by
  apply score_range hn (logHeightBounds hn hr).1
  · have h := (Rat.cast_le (K:=ℝ)).2 (ratio_lower n i.1 i.2)
    push_cast at h
    exact h
  · exact_mod_cast ratio_le_one n i.1 i.2

theorem scoreSum {n : ℕ} (hn : 64 ≤ n) (hr : 0 < (offsets n).card) :
    (∑ i, score n i) ≤ -(((offsets n).card+1 : ℕ):ℝ)-1/16 := by
  have hp : 0 < (QuantitativeArithmetic.height n : ℝ) := by exact_mod_cast height_pos n
  have lp : 0 < Real.log (QuantitativeArithmetic.height n : ℝ) := by
    have h := (logHeightBounds hn hr).1
    have hn' : (64:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  apply score_sum hp lp (fun i => (ratio n i.1 i.2 : ℝ))
    (fun i => by simpa only [Rat.cast_zero] using (Rat.cast_lt (K:=ℝ)).2 (ratio_pos n i.1 i.2))
  have p : (∏ i : QuantitativeRounding.Index ((offsets n).card+1), ratio n i.1 i.2) =
      normalizedProduct n := by
    rw [←ratio_product_eq,←Finset.univ_product_univ,Finset.prod_product]
  have h := normalized_product_saving hn
  rw [←p] at h
  have hh := (Rat.cast_le (K:=ℝ)).2 h
  push_cast at hh
  exact hh

#print axioms scoreBounds
#print axioms scoreSum

end Antihydra.QuantitativeLog
