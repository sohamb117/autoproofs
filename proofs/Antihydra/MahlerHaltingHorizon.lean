import proofs.Antihydra.MahlerHaltingPremiumDeadline

namespace Antihydra.MahlerHaltingHorizon

open MahlerOrbit HaltingResidual MahlerHaltingPlateau MahlerHaltingPremiumDeadline
open private height_floor from proofs.Antihydra.Proof

/-- Time-only bound for the valuation-defined one-candidate deadline. -/
theorem deadline_bound (s : ℕ) : 5*deadline s≤8*s+41 := by
  let k := plateauOrder s/3
  let Y := 19*(height s 8-1)+9
  have floor := height_floor s
  have yp : 0<Y := by dsimp [Y]; omega
  have ys : Y<19*height s 8 := by dsimp [Y]; omega
  have le : 3*k≤padicValNat 2 Y := by
    change 3*(plateauOrder s/3)≤plateauOrder s
    omega
  have div : 2^(3*k)∣Y := (padicValNat_dvd_iff_le (p:=2) (ne_of_gt yp)).2 le
  have start : 2^(s+3*k)<152*3^s := calc
    2^(s+3*k)=2^s*2^(3*k) := pow_add _ _ _
    _ ≤ 2^s*Y := Nat.mul_le_mul_left _ (Nat.le_of_dvd yp div)
    _ < 2^s*(19*height s 8) := Nat.mul_lt_mul_of_pos_left ys (by positivity)
    _ = 19*(2^s*height s 8) := by ring
    _ ≤ 19*(3^s*8) := Nat.mul_le_mul_left _ floor.2
    _ = 152*3^s := by ring
  have hbase : (3:ℕ)^5≤2^8 := by decide
  have high : (152*3^s)^5<2^(37+8*s) := calc
    (152*3^s)^5=152^5*((3:ℕ)^5)^s := by rw [mul_pow]; simp only [←pow_mul,Nat.mul_comm s 5]
    _ ≤ 152^5*((2:ℕ)^8)^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase s)
    _ < 2^37*((2:ℕ)^8)^s := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 2^(37+8*s) := by rw [pow_add,pow_mul]
  have stride : (2:ℕ)^((s+3*k)*5)<2^(37+8*s) := by
    rw [pow_mul]
    exact lt_trans (pow_lt_pow_left₀ start (Nat.zero_le _) (by decide : 5≠0)) high
  have ex := (pow_lt_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp stride
  change 5*(s+3*k+1)≤8*s+41
  omega

/-- An amplified trigger produces a verified negative round within a linear
    horizon in the time and current credit. -/
theorem finite_horizon {t c : ℕ} (hc : credit t 8=c)
    (low : weight t*f t≤9/19+(4/81:ℝ)*(8/27:ℝ)^(plateauOrder (t+c)/3)) :
    ∃ n, 25*n≤64*(t+c)+733 ∧ credit n 8 = -1 := by
  let u := t+c
  let v := u+3*(plateauOrder u/3)
  have b0 := deadline_bound u
  have b1 := deadline_bound (u+3)
  have b2 := deadline_bound (v+6)
  have eq : v+1=deadline u := rfl
  change 5*deadline u≤8*(t+c)+41 at b0
  change 5*deadline (u+3)≤8*(t+c+3)+41 at b1
  rcases amplified_deadlines hc low with first|middle|last
  · exact ⟨deadline u,by omega,first⟩
  · exact ⟨deadline (u+3),by omega,middle⟩
  · exact ⟨deadline (v+6),by omega,last⟩

private theorem credit_cap (n : ℕ) : credit n 8≤2*(n:ℤ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [credit]
    split <;> push_cast <;> omega

/-- Any verified safe prefix controls the genuine infinite Mahler tail at
    every indicated earlier time. -/
theorem lower_from_safe_prefix {t c H : ℕ} (hc : credit t 8=c)
    (safe : ¬haltedBy H 8) (far : 192*t+733≤25*H) :
    9/19+(4/81:ℝ)*(8/27:ℝ)^(plateauOrder (t+c)/3)<weight t*f t := by
  by_contra! low
  obtain ⟨n,nh,bad⟩ := finite_horizon hc low
  have cap := credit_cap t
  have cn : c≤2*t := by omega
  exact safe ⟨n,by omega,by omega⟩

#print axioms deadline_bound
#print axioms finite_horizon
#print axioms lower_from_safe_prefix

end Antihydra.MahlerHaltingHorizon
