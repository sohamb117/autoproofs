import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

namespace RationalSymmetryOrders

/-- A finite cyclic group of roots of unity in an at-most-quadratic cyclotomic
extension has one of these five orders. -/
theorem small_totient (n : ℕ) (pos : 0 < n) (h : n.totient ≤ 2) :
    n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=6 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · exact Or.inl one
    obtain ⟨p,prime,pd⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨m,hm⟩ := pd
    have md : m ∣ n := ⟨p, by simpa [mul_comm] using hm⟩
    have smaller {d : ℕ} (hd : d ∣ n) : d.totient ≤ 2 :=
      (Nat.le_of_dvd (Nat.totient_pos.mpr pos) (Nat.totient_dvd_of_dvd hd)).trans h
    have mp : 0 < m := by by_contra! hz; simp [show m=0 by omega] at hm; omega
    have cp := prime.two_le
    have less : m < n := by rw [hm]; nlinarith
    have bound := smaller (show p ∣ n from ⟨m,hm⟩)
    rw [Nat.totient_prime prime] at bound
    have ph : p=2 ∨ p=3 := by omega
    have mh := ih m less mp (smaller md)
    rcases ph with rfl|rfl <;> rcases mh with rfl|rfl|rfl|rfl|rfl <;> subst n <;>
      first | decide +kernel | (exfalso; revert h; decide +kernel)

#print axioms small_totient
end RationalSymmetryOrders
