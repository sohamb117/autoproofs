import proofs.Antihydra.MahlerHaltingPlateau

namespace Antihydra.MahlerResidualMinimum

open MahlerOrbit MahlerQuarter HaltingResidual
open private bit_real from proofs.Antihydra.MahlerQuarter

/-- At bank four or more, a single even height gives the exact strict floor. -/
private theorem large_even {t : ℕ} (bank : 4≤credit t 8) (hit : evenBit t=1) :
    27/16<weight t*f t := by
  have bit := bit_real t
  rw [hit,Nat.cast_one] at bit
  have pos := (f_bounds (t+1)).1
  have w : (81/16:ℝ)≤weight t := calc
    (81/16:ℝ) = (3/2:ℝ)^(4:ℤ) := by norm_num
    _ ≤ weight t := zpow_le_zpow_right₀ (by norm_num) bank
  have m := mul_le_mul_of_nonneg_right w (f_bounds t).1.le
  linarith

private theorem first_round : 27/16<weight 1*f 1 := by
  have d1 := bit_real 1
  have d2 := bit_real 2
  have d3 := bit_real 3
  have d4 := bit_real 4
  have d5 := bit_real 5
  have d6 := bit_real 6
  norm_num [evenBit,p,height] at d1 d2 d3 d4 d5 d6
  have pos := (f_bounds 7).1
  norm_num [weight,credit,height]
  linarith

/-- Along a prefix whose credit is at least four after time one and whose
last height is even, time zero uniquely minimizes the true scaled residual. -/
theorem minimum_from_integer_prefix {T : ℕ}
    (floor : ∀ s, 2≤s → s≤T → 4≤credit s 8) (last : evenBit T=1) :
    weight 0*f 0<1 ∧ ∀ t, 1≤t → t≤T → 27/16<weight t*f t := by
  constructor
  · simpa [weight,credit] using (f_bounds 0).2
  · intro t pos le
    by_cases one : t=1
    · simpa [one] using first_round
    by_contra! small
    have go (j : ℕ) (bound : t+j≤T) : weight (t+j)*f (t+j)≤27/16 := by
      induction j with
      | zero => simpa using small
      | succ j ih =>
        have prev := ih (by omega)
        rcases bit_cases (t+j) with z|o
        · have d := odd_step (t+j) z
          unfold deficit at d
          rw [Nat.add_succ]
          linarith
        · have high := large_even (floor (t+j) (by omega) (by omega)) o
          linarith
    have at_end := go (T-t) (by omega)
    rw [show t+(T-t)=T by omega] at at_end
    exact (not_lt_of_ge at_end) (large_even (floor T (by omega) le_rfl) last)

#print axioms minimum_from_integer_prefix

end Antihydra.MahlerResidualMinimum
