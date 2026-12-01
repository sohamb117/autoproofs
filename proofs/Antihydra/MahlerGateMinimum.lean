import proofs.Antihydra.MahlerTernaryGate

namespace Antihydra.MahlerGateMinimum

open MahlerOrbit MahlerQuarter HaltingResidual MahlerTernaryGate

/-- A scaled error of a specific rational approximant to the seed constant. -/
theorem approximant_error (t : ℕ) :
    gate t=(2/3:ℝ)^(evenBit t)*(27/8:ℝ)^(evens t)*
      (xi-((height t 8:ℝ)-1)*(2/3:ℝ)^t) := by
  have invpow : (3/2:ℝ)^t*(2/3:ℝ)^t=1 := by rw [←mul_pow]; norm_num
  have shape : f t=xi*(3/2:ℝ)^t-((height t 8:ℝ)-1) := by
    rw [fract_eq,geometric_representation]
    ring
  have residual : f t*(2/3:ℝ)^t=xi-((height t 8:ℝ)-1)*(2/3:ℝ)^t := by
    rw [shape,sub_mul,mul_assoc,invpow,mul_one]
  have wi : weight t=(27/8:ℝ)^(evens t)*(2/3:ℝ)^t := by
    have exp : credit t 8=(((3*evens t:ℕ):ℤ)+(-(t:ℤ))) := by
      rw [credit_eq_evens]
      push_cast
      ring
    unfold weight
    rw [exp,zpow_add₀ (by norm_num : (3/2:ℝ)≠0),zpow_natCast,zpow_neg,zpow_natCast,
      pow_mul,←inv_pow]
    norm_num
  rw [gate,wi,←residual]
  ring

/-- Infimum of the single corrected Mahler observation at sampled times. -/
noncomputable def sampledInf : ℝ := ⨅ m : ℕ, gate (3*m+1)

private theorem bounded : BddBelow (Set.range (fun m : ℕ => gate (3*m+1))) := by
  refine ⟨0,?_⟩
  rintro _ ⟨m,rfl⟩
  unfold gate weight
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (f_bounds _).1.le)

/-- The first failure, if it exists, puts the infimum strictly below 4/9. -/
theorem below_of_halts (halt : ∃ n, haltedBy n 8) : sampledInf<4/9 := by
  classical
  obtain ⟨_,n,_,neg⟩ := halt
  let ex : ∃ j, credit j 8<0 := ⟨n,neg⟩
  let t := Nat.find ex
  obtain ⟨phase,low⟩ := first_crosses (n:=t) (Nat.find_spec ex)
    (fun i le => le_of_not_gt (Nat.find_min ex le))
  have time : 3*(t/3)+1=t := by omega
  have lower : sampledInf≤gate (3*(t/3)+1) := ciInf_le bounded (t/3)
  rw [time] at lower
  exact lower.trans_lt low

theorem above_of_survival (safe : ∀ n, ¬haltedBy n 8) : 9/19≤sampledInf := by
  apply le_ciInf
  intro m
  exact (survival_floor safe (show (3*m+1)%3=1 by omega)).le

/-- An index-free existence criterion separated by a rational interval. -/
theorem halts_iff_infimum {a : ℝ} (lo : 4/9≤a) (hi : a≤9/19) :
    (∃ n, haltedBy n 8) ↔ sampledInf<a := by
  constructor
  · intro h
    exact (below_of_halts h).trans_le lo
  · intro h
    by_contra no
    exact (not_lt_of_ge ((above_of_survival (not_exists.mp no)).trans' hi)) h

#print axioms approximant_error
#print axioms below_of_halts
#print axioms above_of_survival
#print axioms halts_iff_infimum

end Antihydra.MahlerGateMinimum
