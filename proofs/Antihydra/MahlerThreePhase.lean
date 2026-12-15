import proofs.Antihydra.MahlerHaltingPlateau

namespace Antihydra.MahlerThreePhase

open MahlerOrbit MahlerQuarter HaltingResidual MahlerHaltingPlateau
open private bit_real from proofs.Antihydra.MahlerQuarter
open private credit_step from proofs.Antihydra.HaltingResidual

/-- Maximum of three consecutive fractional parts on the genuine orbit. -/
noncomputable def window (t : ℕ) : ℝ := max (f t) (max (f (t+1)) (f (t+2)))

/-- At phase 1 modulo 3 this factor equals (3/2) to the current credit minus two. -/
noncomputable def observed (t : ℕ) : ℝ := ((4/9:ℝ)*weight t)*window t

private theorem zero_of_small {t : ℕ} (lo : f t≤1/3) : evenBit t=0 := by
  rcases bit_cases t with z|o
  · exact z
  · have eq := bit_real t
    rw [o,Nat.cast_one] at eq
    linarith [(f_bounds (t+1)).1]

/-- Every first negative round belongs to the sampled phase and its
three-fraction observation lies strictly below eight twenty-sevenths. -/
theorem first_crosses {t : ℕ} (bad : credit t 8<0) (prior : ∀ i<t, 0≤credit i 8) :
    t%3=1 ∧ observed t<8/27 := by
  have bank : credit t 8 = -1 := by
    cases t with
    | zero => simp [credit] at bad
    | succ i =>
      have prev := prior i (by omega)
      have step := credit_step i
      split at step <;> omega
  have form := credit_eq_evens t
  refine ⟨by omega,?_⟩
  have bound : window t<1 := max_lt (f_bounds t).2
    (max_lt (f_bounds (t+1)).2 (f_bounds (t+2)).2)
  norm_num [observed,weight,bank]
  linarith

/-- At nonnegative credit a crossing has one exact future negative round,
determined solely by time and current bank. -/
theorem exact_deadline {t c : ℕ} (phase : t%3=1) (bank : credit t 8=c)
    (low : observed t≤1/3) : credit (t+c+1) 8 = -1 := by
  have form := credit_eq_evens t
  have positive : 2≤credit t 8 := by omega
  have w : 9/4≤weight t := calc
    (9/4:ℝ) = (3/2:ℝ)^(2:ℤ) := by norm_num
    _ ≤ weight t := zpow_le_zpow_right₀ (by norm_num) positive
  have scale : 1≤(4/9:ℝ)*weight t := by linarith
  have f0 : f t≤window t := le_max_left _ _
  have f1 : f (t+1)≤window t := (le_max_left _ _).trans (le_max_right _ _)
  have f2 : f (t+2)≤window t := (le_max_right _ _).trans (le_max_right _ _)
  have up := mul_le_mul_of_nonneg_right scale ((f_bounds t).1.le.trans f0)
  change ((4/9:ℝ)*weight t)*window t≤1/3 at low
  have cap : window t≤1/3 := by linarith
  have eq0 := bit_real t
  have eq1 := bit_real (t+1)
  rw [zero_of_small (f0.trans cap),Nat.cast_zero] at eq0
  rw [zero_of_small (f1.trans cap),Nat.cast_zero] at eq1
  have eq : (4/9:ℝ)*f (t+2)=f t := by linarith
  have gain := mul_le_mul_of_nonneg_left f2 (show 0≤(4/9:ℝ)*weight t by linarith)
  have small : weight t*f t≤1/3 := calc
    weight t*f t = ((4/9:ℝ)*weight t)*f (t+2) := by rw [←eq]; ring
    _ ≤ _ := gain
    _ ≤ _ := low
  obtain ⟨zerobank,landing⟩ := initial_descent bank (by linarith)
  have zero := zero_of_small (landing.trans_le small)
  rw [credit_step,zero,zerobank]
  decide

/-- The normalized maximum yields a one-in-three equivalence at every
threshold in this closed interval. -/
theorem halts_iff_maximum {a : ℝ} (lo : 8/27≤a) (hi : a≤1/3) :
    (∃ n, haltedBy n 8) ↔ ∃ t, t%3=1 ∧ observed t≤a := by
  constructor
  · rintro ⟨_,n,_,hn⟩
    classical
    let ex : ∃ i, credit i 8<0 := ⟨n,hn⟩
    let t := Nat.find ex
    have prior (i : ℕ) (lt : i<t) : 0≤credit i 8 := le_of_not_gt (Nat.find_min ex lt)
    obtain ⟨phase,bound⟩ := first_crosses (t:=t) (Nat.find_spec ex) prior
    exact ⟨t,phase,bound.le.trans lo⟩
  · rintro ⟨t,phase,cross⟩
    by_cases bad : credit t 8<0
    · exact ⟨t,t,le_rfl,bad⟩
    · let c := (credit t 8).toNat
      have bank : credit t 8=c := by dsimp [c]; omega
      have fail := exact_deadline phase bank (cross.trans hi)
      exact ⟨t+c+1,t+c+1,le_rfl,by omega⟩

#print axioms first_crosses
#print axioms exact_deadline
#print axioms halts_iff_maximum

end Antihydra.MahlerThreePhase
