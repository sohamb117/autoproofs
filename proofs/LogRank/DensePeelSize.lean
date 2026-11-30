import Mathlib.Data.Nat.Basic
import Mathlib.Order.Monotone.Basic

/-! A peeling schedule that removes at least a 1/f fraction of the
remaining integer volume each time becomes empty within f(s+1) steps
when its starting volume is at most 2^s. -/

namespace LogRank.DensePeelSize

/-- Every block of `f` successive removals at least halves the volume. -/
theorem block_half (V : ℕ → ℕ) (f : ℕ) (hf : 0 < f)
    (step : ∀ j, f*V (j+1) ≤ (f-1)*V j) (t : ℕ) : 2*V (t+f) ≤ V t := by
  have loss (j : ℕ) : f*V (j+1)+V j ≤ f*V j := by
    have h := Nat.add_le_add_right (step j) (V j)
    have eqn : (f-1)*V j + V j = f*V j := by
      rw [← Nat.succ_mul, show (f-1).succ = f by omega]
    exact h.trans_eq eqn
  have dec : Antitone V := antitone_nat_of_succ_le (fun j ↦ by
    have h : f*V (j+1) ≤ f*V j := (Nat.le_add_right _ _).trans (loss j)
    exact Nat.le_of_mul_le_mul_left h hf)
  let m := V (t+f)
  have total (k : ℕ) (hk : k ≤ f) : f*V (t+k)+k*m ≤ f*V t := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have lo : m ≤ V (t+k) := dec (by omega : t+k ≤ t+f)
      have h := loss (t+k)
      have use : f*V (t+k+1)+m ≤ f*V (t+k) := (Nat.add_le_add_left lo _).trans h
      rw [Nat.succ_mul,← Nat.add_assoc, ← Nat.add_assoc t k 1]
      omega
  have h := total f le_rfl
  change f*V (t+f)+f*V (t+f) ≤ f*V t at h
  have h' : f*(2*V (t+f)) ≤ f*V t := by rwa [Nat.two_mul,Nat.mul_add]
  exact Nat.le_of_mul_le_mul_left h' hf

/-- A power-of-two starting capacity permits this many peeling steps. -/
theorem vanishes (V : ℕ → ℕ) (f s : ℕ) (hf : 0 < f) (initial : V 0 ≤ 2^s)
    (step : ∀ j, f*V (j+1) ≤ (f-1)*V j) : V (f*(s+1)) = 0 := by
  have mass (k : ℕ) : 2^k*V (f*k) ≤ V 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_succ f k, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left (2^k) (block_half V f hf step (f*k))).trans ih
  apply Nat.eq_zero_of_not_pos
  intro h
  have pos : 1 ≤ V (f*(s+1)) := h
  have lower : 2^(s+1) ≤ 2^(s+1)*V (f*(s+1)) := Nat.le_mul_of_pos_right _ pos
  have both := lower.trans ((mass (s+1)).trans initial)
  have positive : 0<(2:ℕ)^s := Nat.two_pow_pos s
  rw [Nat.pow_succ] at both
  omega

/-- Only the transitions before the deadline matter. -/
theorem vanishes_of_prefix (V : ℕ → ℕ) (f s : ℕ) (hf : 0 < f) (initial : V 0 ≤ 2^s)
    (step : ∀ j, j < f*(s+1) → f*V (j+1) ≤ (f-1)*V j) : V (f*(s+1)) = 0 := by
  let t := f*(s+1)
  let W (j : ℕ) := if j ≤ t then V j else 0
  have next (j : ℕ) : f*W (j+1) ≤ (f-1)*W j := by
    by_cases h : j < t
    · simpa [W,Nat.le_of_lt h,show j+1 ≤ t by omega] using step j h
    · simp [W,show ¬j+1 ≤ t by omega]
  have root : W 0 ≤ 2^s := by simpa [W] using initial
  simpa [W,t] using vanishes W f s hf root next

end LogRank.DensePeelSize
