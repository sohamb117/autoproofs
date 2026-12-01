import proofs.Antihydra.HaltingResidual

namespace Antihydra.MahlerTernaryGate

open MahlerOrbit MahlerQuarter HaltingResidual
open private bit_real from proofs.Antihydra.MahlerQuarter
open private credit_step from proofs.Antihydra.HaltingResidual

/-- The scaled Mahler residual, multiplied by 2/3 at an even height. -/
noncomputable def gate (t : ℕ) : ℝ := (2/3:ℝ)^(evenBit t)*(weight t*f t)

/-- At the first negative-credit time, either possible current digit gives
a corrected observation strictly below four ninths. -/
theorem first_crosses {n : ℕ} (bad : credit n 8<0) (prior : ∀ i<n, 0≤credit i 8) :
    n%3=1 ∧ gate n<4/9 := by
  have bank : credit n 8 = -1 := by
    cases n with
    | zero => simp [credit] at bad
    | succ i =>
      have prev := prior i (by omega)
      have step := credit_step i
      split at step <;> omega
  have mask := credit_eq_evens n
  refine ⟨by omega,?_⟩
  rcases bit_cases n with e|e
  · have z := bit_real n
    rw [e,Nat.cast_zero] at z
    have bound := (f_bounds (n+1)).2
    norm_num [gate,e,weight,bank]
    linarith
  · have bound := (f_bounds n).2
    norm_num [gate,e,weight,bank]
    linarith

/-- Every solvent orbit time in the sampled residue class has a corrected
observation strictly above nine nineteenths. -/
theorem survival_floor (safe : ∀ n, ¬haltedBy n 8) {t : ℕ} (phase : t%3=1) :
    9/19<gate t := by
  rcases bit_cases t with e|e
  · simp only [gate,e,pow_zero,one_mul]
    by_contra! low
    obtain ⟨n,h⟩ := halts_of_le low
    exact safe n h
  · have nonneg : 0≤credit t 8 := le_of_not_gt (fun bad => safe t ⟨t,le_rfl,bad⟩)
    have form := credit_eq_evens t
    have bank : 2≤credit t 8 := by omega
    have z := bit_real t
    rw [e,Nat.cast_one] at z
    have p := (f_bounds (t+1)).1
    have w : 9/4≤weight t := calc
      (9/4:ℝ) = (3/2:ℝ)^(2:ℤ) := by norm_num
      _ ≤ weight t := zpow_le_zpow_right₀ (by norm_num) bank
    have prod := mul_le_mul_of_nonneg_right w (f_bounds t).1.le
    simp only [gate,e,pow_one]
    linarith

/-- Every threshold in the closed interval gives an exact one-in-three test
on the genuine Mahler orbit. -/
theorem halts_iff_gate {a : ℝ} (lo : 4/9≤a) (hi : a≤9/19) :
    (∃ n, haltedBy n 8) ↔ ∃ t, t%3=1 ∧ gate t≤a := by
  constructor
  · rintro ⟨_,n,_,hn⟩
    classical
    let ex : ∃ i, credit i 8<0 := ⟨n,hn⟩
    let t := Nat.find ex
    have prior (i : ℕ) (lt : i<t) : 0≤credit i 8 := le_of_not_gt (Nat.find_min ex lt)
    obtain ⟨phase,low⟩ := first_crosses (n:=t) (Nat.find_spec ex) prior
    exact ⟨t,phase,low.le.trans lo⟩
  · rintro ⟨t,phase,cross⟩
    by_contra contrary
    exact (not_lt_of_ge (cross.trans hi)) (survival_floor (not_exists.mp contrary) phase)

#print axioms first_crosses
#print axioms survival_floor
#print axioms halts_iff_gate

end Antihydra.MahlerTernaryGate
