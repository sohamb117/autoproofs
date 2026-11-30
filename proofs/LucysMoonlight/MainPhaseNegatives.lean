import proofs.LucysMoonlight.ResetInverse
import proofs.LucysMoonlight.MainPhaseCertificate

/-! Exact negative teaching constraints for single-main-phase certificates.
These exclusions do not assert global nonhalting: rejected checkpoints may
reset and later halt. The universal orbit is shared across all fuel values. -/

namespace Autoproofs.LucysMoonlight

/-- A main-phase certificate contains every funded universal main prefix
from any one of its checkpoint members. No native orbit data is assumed. -/
theorem MainPhaseCertificate.universal_prefix_mem {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) (j a : Nat)
    (hfund : phaseWeight j ≤ a) (hi : I a 8) :
    I (a - phaseWeight j) (2 * halfRun j 4) := by
  induction j with
  | zero => simpa [phaseWeight, halfRun] using hi
  | succ j ih =>
    have hfund' : phaseWeight j ≤ a := by
      simp only [phaseWeight] at hfund
      omega
    have hp := ih hfund'
    have hc : mainCost (2*halfRun j 4) ≤ a-phaseWeight j := by
      simp only [phaseWeight] at hfund
      omega
    have hn := hI.closed (a-phaseWeight j) (2*halfRun j 4) hc hp
    rw [main_even] at hn
    have he : a-phaseWeight j-mainCost (2*halfRun j 4) = a-phaseWeight (j+1) := by
      simp only [phaseWeight]
      omega
    rw [he] at hn
    exact hn

/-- Every cumulative fuel value reaches a forbidden zero-first-counter
boundary. This includes j=0 and the checkpoint (0,8). -/
theorem MainPhaseCertificate.excludes_weight_checkpoint {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) (j : Nat) : ¬ I (phaseWeight j) 8 := by
  intro hi
  have hn := hI.universal_prefix_mem j (phaseWeight j) (by omega) hi
  simp only [Nat.sub_self] at hn
  exact hI.excludes_zero (2*halfRun j 4) hn

/-- A cost-two gap whose universal half-counter residue is one reaches
the forbidden direct-reset boundary (a=1,b%3=2). -/
theorem MainPhaseCertificate.excludes_reset_checkpoint {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) (j : Nat) (hr : halfRun j 4 % 3 = 1) :
    ¬ I (phaseWeight j+1) 8 := by
  intro hi
  have hn := hI.universal_prefix_mem j (phaseWeight j+1) (by omega) hi
  have he : phaseWeight j+1-phaseWeight j = 1 := by omega
  rw [he] at hn
  exact hI.excludes_reset (2*halfRun j 4) (by omega) hn

/-- When the next cost is one, the apparent one-unit gap is exactly the
next cumulative weight, so the zero-boundary family already covers it. -/
theorem phase_weight_next_of_zero_residue (j : Nat) (hr : halfRun j 4 % 3 = 0) :
    phaseWeight (j+1) = phaseWeight j+1 := by
  simp only [phaseWeight, half_cost, if_pos hr]

/-- The other cost-two gap really halts in the first phase. This fact does
not imply that every possible certificate must contain that checkpoint. -/
theorem reset_free_halt_of_half_residue_two (j : Nat) (hr : halfRun j 4 % 3 = 2) :
    run (j+1) (some (phaseWeight j+1,8)) = none := by
  rw [run_add, main_prefix j (phaseWeight j+1) (by omega)]
  have he : phaseWeight j+1-phaseWeight j = 1 := by omega
  rw [he]
  have hb : (2*halfRun j 4)%3 = 1 := by omega
  have hs := (step_eq_halt_iff 1 (2*halfRun j 4)).2 ⟨rfl,hb⟩
  simp only [run,hs]

end Autoproofs.LucysMoonlight
