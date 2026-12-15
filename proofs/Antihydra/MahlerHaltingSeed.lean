import proofs.Antihydra.MahlerHaltingCheckpoint
import proofs.Antihydra.MahlerResidualMinimum
import proofs.Antihydra.SeedMillion

namespace Antihydra.MahlerHaltingSeed

open MahlerOrbit MahlerQuarter HaltingResidual MahlerHaltingPlateau MahlerHaltingCheckpoint
open private bit_real from proofs.Antihydra.MahlerQuarter
open private block128 endpoint128 Reached fast fast_eq from proofs.Antihydra.SeedMillion
open private block4 block5 block7 block10 block15 block22 block33 block49 block73 block109 from proofs.Antihydra.SeedMillion
open private add_steps valid_evaluate from proofs.Antihydra.PrefixCertificate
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


private theorem spend_bound (n j : ℕ) : credit n 8-(j:ℤ)≤credit (n+j) 8 := by
  induction j with
  | zero => simp
  | succ j ih =>
    change credit n 8-((j+1:ℕ):ℤ)≤credit (n+j) 8+
      (if height (n+j) 8%2=0 then 2 else -1)
    split <;> push_cast <;> omega

private theorem covered {n h hi : ℕ} {c : ℤ} (prev : Reached n h c)
    (room : (hi:ℤ)-n+4≤c) {s : ℕ} (inside : n≤s ∧ s≤hi) : 4≤credit s 8 := by
  have spent := spend_bound n (s-n)
  rw [show n+(s-n)=s by omega,prev.2.1] at spent
  omega

private theorem first_block_floor {s : ℕ} (lo : 2≤s) (hi : s≤32768) :
    4≤credit s 8 := by
  have computed : 0≤(fast 12 18).floor := by decide +kernel
  rw [fast_eq 12] at computed
  have floor := (valid_evaluate (12+3) 18).2.2 (s-2) (by norm_num; omega)
  have middle := (add_steps 2 (s-2) 8).2
  rw [show 2+(s-2)=s by omega,show height 2 8=18 by decide,show credit 2 8=4 by decide] at middle
  omega

/-- A short separately checked initial block and ten existing authenticated
credit endpoints give a lower bound of four through the million-round prefix. -/
theorem bank_floor_million (s : ℕ) (lo : 2≤s) (hi : s≤1048576) : 4≤credit s 8 := by
  have where_s : s≤32768 ∨
      (32768≤s ∧ s≤40960) ∨
      (40960≤s ∧ s≤57344) ∨
      (57344≤s ∧ s≤81920) ∨
      (81920≤s ∧ s≤122880) ∨
      (122880≤s ∧ s≤180224) ∨
      (180224≤s ∧ s≤270336) ∨
      (270336≤s ∧ s≤401408) ∨
      (401408≤s ∧ s≤598016) ∨
      (598016≤s ∧ s≤892928) ∨
      (892928≤s ∧ s≤1048576) := by omega
  rcases where_s with at_s|at_s|at_s|at_s|at_s|at_s|at_s|at_s|at_s|at_s|at_s
  · exact first_block_floor lo at_s
  · exact covered (hi:=40960) block4 (by decide) at_s
  · exact covered (hi:=57344) block5 (by decide) at_s
  · exact covered (hi:=81920) block7 (by decide) at_s
  · exact covered (hi:=122880) block10 (by decide) at_s
  · exact covered (hi:=180224) block15 (by decide) at_s
  · exact covered (hi:=270336) block22 (by decide) at_s
  · exact covered (hi:=401408) block33 (by decide) at_s
  · exact covered (hi:=598016) block49 (by decide) at_s
  · exact covered (hi:=892928) block73 (by decide) at_s
  · exact covered (hi:=1048576) block109 (by decide) at_s

/-- The stronger unique-minimum statement, completely verified by the kernel
through 2^20 without assuming the external integer replay. -/
theorem minimum_million : weight 0*f 0<1 ∧
    ∀ t, 1≤t → t≤1048576 → 27/16<weight t*f t :=
  MahlerResidualMinimum.minimum_from_integer_prefix bank_floor_million million_even

#print axioms bank_floor_million
#print axioms minimum_million

#print axioms prefix_of_even_checkpoint
#print axioms first_million

end Antihydra.MahlerHaltingSeed
