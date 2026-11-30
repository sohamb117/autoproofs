import proofs.Antihydra.MahlerHaltingCheckpoint
import proofs.Antihydra.SeedMillion

namespace Antihydra.MahlerHaltingSeed

open MahlerOrbit MahlerQuarter HaltingResidual MahlerHaltingPlateau MahlerHaltingCheckpoint
open private bit_real from proofs.Antihydra.MahlerQuarter
open private block128 endpoint128 from proofs.Antihydra.SeedMillion
set_option maxRecDepth 2048
set_option Elab.async false
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576

/-- One even height at credit at least two suffices to certify all earlier
real-residual inequalities in a safe prefix. -/
theorem prefix_of_even_checkpoint {T t c : ℕ} (le : t≤T) (hc : credit t 8=c)
    (safe : ¬haltedBy T 8) (cp : 2≤credit T 8) (hit : evenBit T=1) :
    9/19+(4/81:ℝ)*(8/27:ℝ)^(plateauOrder (t+c)/3)<weight t*f t := by
  have bit := bit_real T
  rw [hit,Nat.cast_one] at bit
  have pos := (f_bounds (T+1)).1
  have fl : 1/3<f T := by linarith
  have w : (9/4:ℝ)≤weight T := calc
    (9/4:ℝ) = (3/2:ℝ)^(2:ℤ) := by norm_num
    _ ≤ weight T := zpow_le_zpow_right₀ (by norm_num) cp
  have m := mul_le_mul_of_nonneg_right w (f_bounds T).1.le
  exact checkpoint_excludes le hc (fun n h => le_of_not_gt (fun bad => safe ⟨n,h,bad⟩))
    (by linarith)

private theorem endpoint_even : 1-endpoint128%2=1 := by decide +kernel

private theorem bit_of_endpoint {n h : ℕ} (eq : height n 8=h) (eval : 1-h%2=1) : evenBit n=1 := by
  simpa only [evenBit,p,eq] using eval

private theorem million_even : evenBit 1048576=1 :=
  bit_of_endpoint (n:=1048576) (h:=endpoint128) block128.1 endpoint_even

private theorem million_credit : 2≤credit 1048576 8 :=
  (by decide : (2:ℤ)≤522584).trans_eq SeedMillion.summary.2.symm

/-- Kernel-checked pointwise lower bound for every real tail up to the
million-round integer checkpoint. -/
theorem first_million {t c : ℕ} (le : t≤1048576) (hc : credit t 8=c) :
    9/19+(4/81:ℝ)*(8/27:ℝ)^(plateauOrder (t+c)/3)<weight t*f t :=
  prefix_of_even_checkpoint le hc SeedMillion.summary.1 million_credit million_even

#print axioms prefix_of_even_checkpoint
#print axioms first_million

end Antihydra.MahlerHaltingSeed
