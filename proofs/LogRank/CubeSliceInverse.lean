import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-! A central binomial coefficient controls the dimension of the
Boolean cube whenever one or two middle slices occupy a given fraction.
The proof uses only the exact coefficient recurrence and integer powers. -/

namespace LogRank.CubeSliceInverse

/-- Squared middle-slice bound for an even-dimensional cube. -/
theorem central_square (m : ℕ) :
    m.centralBinom^2*(3*m+1) ≤ (4^m)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    apply Nat.le_of_mul_le_mul_left (c:=(m+1)^2) _ (by positivity)
    calc (m+1)^2 * ((m+1).centralBinom^2*(3*(m+1)+1))
          = ((m+1)*(m+1).centralBinom)^2*(3*(m+1)+1) := by ring
         _ = m.centralBinom^2*((2*(2*m+1))^2*(3*(m+1)+1)) := by
           rw [Nat.succ_mul_centralBinom_succ]
           ring
         _ ≤ m.centralBinom^2*((m+1)^2*16*(3*m+1)) := by
           apply Nat.mul_le_mul_left
           nlinarith
         _ = ((m+1)^2*16)*(m.centralBinom^2*(3*m+1)) := by ring
         _ ≤ ((m+1)^2*16)*(4^m)^2 := Nat.mul_le_mul_left _ ih
         _ = (m+1)^2*(4^(m+1))^2 := by rw [pow_succ 4 m]; ring

private theorem next_even (m : ℕ) : (m+1).centralBinom = 2*(2*m+1).choose m := by
  rw [Nat.centralBinom_eq_two_mul_choose,show 2*(m+1)=(2*m+1)+1 by omega,Nat.choose_succ_succ']
  have symmetric : (2*m+1).choose (m+1) = (2*m+1).choose m := by
    convert Nat.choose_symm (show m≤2*m+1 by omega) using 2
    omega
  rw [symmetric]
  omega

private theorem even_power (m : ℕ) : 2^(2*m) = (4 : ℕ)^m := by rw [pow_mul]; rfl

/-- The normalized middle coefficient of an odd column of Pascal's
triangle equals that of the following even column. -/
theorem middle_square (s : ℕ) :
    (s.choose (s/2))^2*(3*((s+1)/2)+1) ≤ (2^s)^2 := by
  obtain ⟨m,even|odd⟩ : ∃ m, s=2*m ∨ s=2*m+1 := ⟨s/2,by omega⟩
  · subst s
    rw [show 2*m/2=m by omega,show (2*m+1)/2=m by omega,even_power]
    exact central_square m
  · subst s
    rw [show (2*m+1)/2=m by omega,show (2*m+1+1)/2=m+1 by omega,pow_succ 2 (2*m),even_power]
    have next := central_square (m+1)
    rw [next_even,pow_succ 4 m] at next
    nlinarith only [next]

/-- Quantitative inverse for a union of two middle slices. -/
theorem inverse_strong (s H : ℕ) (mass : 2^s ≤ H*2*s.choose (s/2)) :
    3*s+2 ≤ 8*H^2 := by
  have both := (middle_square s).trans (Nat.pow_le_pow_left mass 2)
  have nonzero : 0 < (s.choose (s/2))^2 := Nat.pow_pos (Nat.choose_pos (show s/2≤s by omega))
  have bound : 3*((s+1)/2)+1 ≤ 4*H^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=(s.choose (s/2))^2) _ nonzero
    nlinarith only [both]
  omega

theorem inverse (s H : ℕ) (mass : 2^s ≤ H*2*s.choose (s/2)) : s ≤ 8*H^2 := by
  have bound := inverse_strong s H mass
  omega

end LogRank.CubeSliceInverse
