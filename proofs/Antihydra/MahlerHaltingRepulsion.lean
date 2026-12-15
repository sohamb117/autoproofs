import proofs.Antihydra.MahlerHaltingPremium

namespace Antihydra.MahlerHaltingRepulsion

open MahlerOrbit HaltingResidual MahlerHaltingPlateau AcceleratedTerminalPlateau

/-- The positive integer recording the length of the neutral plateau. -/
def signal (s : ℕ) : ℕ := 19*(height s 8-1)+9

private theorem signal_bound (s : ℕ) :
    (1:ℝ) ≤ (signal s:ℝ)^3*((8/27:ℝ)^(plateauOrder s/3))^5 := by
  let k := plateauOrder s/3
  have pos : 0<signal s := by unfold signal; omega
  have le : 3*k≤padicValNat 2 (signal s) := by
    change 3*(plateauOrder s/3)≤plateauOrder s
    omega
  have dvd : (8:ℕ)^k∣signal s := by
    rw [show (8:ℕ)=2^3 by decide,←pow_mul]
    exact (padicValNat_dvd_iff_le (p:=2) (ne_of_gt pos)).2 le
  have nl := Nat.le_of_dvd pos dvd
  have rl : (8:ℝ)^k≤(signal s:ℝ) := by exact_mod_cast nl
  have base : (1:ℝ)≤8^3*(8/27)^5 := by norm_num
  have lower := one_le_pow₀ (n:=k) base
  have eq : ((8:ℝ)^3*(8/27)^5)^k=((8:ℝ)^k)^3*((8/27:ℝ)^k)^5 := by
    rw [mul_pow]
    simp only [←pow_mul,Nat.mul_comm 3 k,Nat.mul_comm 5 k]
  rw [eq] at lower
  exact lower.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) rl 3) (by positivity))

private theorem threshold_of_polynomial {u : ℕ} {Q A : ℝ} (nonneg : 0≤A)
    (low : (signal u:ℝ)^3*(Q-9/19)^5≤A^5) :
    Q≤9/19+A*(8/27:ℝ)^(plateauOrder u/3) := by
  by_contra! high
  let k := plateauOrder u/3
  let a := (8/27:ℝ)^k
  have posA : 0<a := by dsimp [a]; positivity
  have posY : 0<(signal u:ℝ)^3 := by
    have z : 0<signal u := by unfold signal; omega
    positivity
  have hg : A*a < Q-9/19 := by
    change 9/19+A*a < Q at high
    linarith
  have raised := pow_lt_pow_left₀ hg (show (0:ℝ)≤A*a by positivity) (by decide : 5≠0)
  rw [mul_pow] at raised
  have sb : (1:ℝ)≤(signal u:ℝ)^3*a^5 := signal_bound u
  have fail : A^5 < (signal u:ℝ)^3*(Q-9/19)^5 := calc
    A^5 = A^5*1 := by ring
    _ ≤ A^5*((signal u:ℝ)^3*a^5) :=
      mul_le_mul_of_nonneg_left sb (by positivity)
    _ = (signal u:ℝ)^3*(A^5*a^5) := by ring
    _ < _ := mul_lt_mul_of_pos_left raised posY
  exact (not_lt_of_ge low) fail

/-- A signed polynomial inequality using only the landing height and the
genuine scaled residual forces an exact negative-credit round. -/
theorem polynomial_deadline {t c : ℕ} (hc : credit t 8=c)
    (low : (signal (t+c):ℝ)^3*(weight t*f t-9/19)^5≤(4/513:ℝ)^5) :
    credit (t+c+3*(plateauOrder (t+c)/3)+1) 8 = -1 :=
  scaled_deadline hc (threshold_of_polynomial (by norm_num) low)

/-- The larger polynomial threshold implies existence of a negative round. -/
theorem polynomial_halting {t c : ℕ} (hc : credit t 8=c)
    (low : (signal (t+c):ℝ)^3*(weight t*f t-9/19)^5≤(4/81:ℝ)^5) :
    ∃ n, haltedBy n 8 :=
  MahlerHaltingPremium.amplified_trigger hc (threshold_of_polynomial (by norm_num) low)

/-- Permanent solvency imposes a strict residual gap at every time. -/
theorem repulsion_of_survival (safe : ∀ n, 0≤credit n 8) {t c : ℕ}
    (hc : credit t 8=c) :
    (4/81:ℝ)^5 < (signal (t+c):ℝ)^3*(weight t*f t-9/19)^5 := by
  by_contra! low
  obtain ⟨n,m,_,bad⟩ := polynomial_halting hc low
  exact (not_lt_of_ge (safe m)) bad

#print axioms polynomial_deadline
#print axioms polynomial_halting
#print axioms repulsion_of_survival

end Antihydra.MahlerHaltingRepulsion
