import proofs.Antihydra.GenerationDrift

namespace Antihydra.GenerationLastExitPhase

open MahlerOrbit MahlerQuarter GenerationDrift
open private bit_real from proofs.Antihydra.MahlerQuarter
open private hits_step from proofs.Antihydra.GenerationDrift

/-- If every nonempty prefix is strictly below one third, its j-th hit
has offset at least 3j, numbering hits from one and offsets from zero.
The geometric sum keeps track of exactly the hits seen so far. -/
theorem prefix_mass {s L : ℕ}
    (h : ∀ d, 0<d → d≤L → 3*(evens (s+d)-evens s)<d) :
    f s-(2/3:ℝ)^L*f (s+L) ≤ (8/57:ℝ)*(1-(2/3:ℝ)^(3*hits s L)) := by
  have claim (d : ℕ) : d≤L →
      f s-(2/3:ℝ)^d*f (s+d) ≤ (8/57:ℝ)*(1-(2/3:ℝ)^(3*hits s d)) := by
    induction d with
    | zero => simp [hits]
    | succ d ih =>
      intro dl
      have prev := ih (by omega)
      have step : f s-(2/3:ℝ)^(d+1)*f (s+(d+1)) =
          (f s-(2/3:ℝ)^d*f (s+d))+(2/3:ℝ)^d*(evenBit (s+d):ℝ)/3 := by
        rw [pow_succ, Nat.add_succ]
        linear_combination -(2/3:ℝ)^d/3 * bit_real (s+d)
      rw [step,hits_step]
      rcases bit_cases (s+d) with bit|bit
      · simpa only [bit,Nat.cast_zero,mul_zero,zero_div,add_zero] using prev
      · have limit := h (d+1) (by omega) dl
        change 3*hits s (d+1)<d+1 at limit
        rw [hits_step,bit] at limit
        have wait : 3*(hits s d+1)≤d := by omega
        have decay := pow_le_pow_of_le_one (by norm_num : 0≤(2/3:ℝ)) (by norm_num) wait
        have geom : (2/3:ℝ)^(3*(hits s d+1))=(2/3:ℝ)^(3*hits s d)*(8/27) := by
          rw [Nat.mul_add,pow_add]
          norm_num
        rw [geom] at decay
        rw [bit,geom]
        push_cast
        linarith
  exact claim L le_rfl

/-- The phase at the start of such an actual window has an exponentially
small finite-horizon correction above the infinite extremal phase 8/57. -/
theorem phase_bound {s L : ℕ}
    (h : ∀ d, 0<d → d≤L → 3*(evens (s+d)-evens s)<d) :
    f s < 8/57+(2/3:ℝ)^L := by
  have mass := prefix_mass h
  have tail := mul_lt_mul_of_pos_left (f_bounds (s+L)).2
    (show 0<(2/3:ℝ)^L by positivity)
  have remaining : 0≤(2/3:ℝ)^(3*hits s L) := by positivity
  linarith

#print axioms prefix_mass
#print axioms phase_bound

end Antihydra.GenerationLastExitPhase
