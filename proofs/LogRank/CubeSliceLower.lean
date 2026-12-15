import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-! A lower bound on the size of the middle slice, uniform in the
positive even dimension. The square-index form uses only natural numbers. -/

namespace LogRank.CubeSliceLower

/-- The middle slice of the 2m-dimensional cube has density at least
one over twice the square root of m. -/
theorem squared (m : ℕ) (hm : 0 < m) :
    (4 ^ m)^2 ≤ m.centralBinom^2 * (4*m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases zero : m = 0
    · subst m
      decide
    · have prev := ih (Nat.pos_of_ne_zero zero)
      apply Nat.le_of_mul_le_mul_right (c := m+1) _ (by positivity)
      calc (4^(m+1))^2 * (m+1) = (4^m)^2 * (16*(m+1)) := by rw [pow_succ 4 m]; ring
           _ ≤ (m.centralBinom^2 * (4*m)) * (16*(m+1)) := Nat.mul_le_mul_right _ prev
           _ ≤ (m.centralBinom^2 * (4*m)) * (16*(m+1)) + 16*m.centralBinom^2 :=
             Nat.le_add_right _ _
           _ = 4 * (2*(2*m+1)*m.centralBinom)^2 := by ring
           _ = ((m+1).centralBinom^2 * (4*(m+1))) * (m+1) := by
             rw [← Nat.succ_mul_centralBinom_succ]
             ring

/-- In dimension 2t² the middle slice has density at least 1/(2t). -/
theorem square_index (t : ℕ) (ht : 0 < t) :
    4^(t^2) ≤ 2*t*(t^2).centralBinom := by
  have bound := squared (t^2) (by positivity)
  by_contra! lt
  have contra := Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)
  nlinarith only [bound,contra]

end LogRank.CubeSliceLower
