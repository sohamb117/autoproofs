import Mathlib.Tactic

/-! A product of rank budgets allows a different degree to account for
each split. The other factors only need to be monotone. -/

namespace LogRank.MomentMenuBudget

open Finset

/-- Multiplying the two summands by separately bounded weights preserves
an additive budget, up to their common upper bound. -/
theorem weighted (a b p s t q : ℕ) (split : a+b≤p) (hs : s≤q) (ht : t≤q) :
    a*s+b*t ≤ p*q := calc
  _ ≤ a*q+b*q := Nat.add_le_add (Nat.mul_le_mul_left a hs) (Nat.mul_le_mul_left b ht)
  _ = (a+b)*q := (Nat.add_mul ..).symm
  _ ≤ _ := Nat.mul_le_mul_right q split

/-- One additively decreasing factor suffices when all other factors
are individually nonincreasing in both children. -/
theorem product_split {J : Type*} [Fintype J] (p l u : J → ℕ) (i : J)
    (hl : ∀ j,l j≤p j) (hu : ∀ j,u j≤p j) (split : l i+u i≤p i) :
    (∏ j,l j)+(∏ j,u j) ≤ ∏ j,p j := by
  classical
  rw [←mul_prod_erase univ l (mem_univ i), ←mul_prod_erase univ u (mem_univ i),
    ←mul_prod_erase univ p (mem_univ i)]
  apply weighted _ _ _ _ _ _ split
  · exact prod_le_prod' (fun j _ ↦ hl j)
  · exact prod_le_prod' (fun j _ ↦ hu j)

/-- L rank products, each with exponents bounded in terms of the same
input dimension, admit one common binary exponent bound. -/
theorem menu_cap (L K d : ℕ) (t v : Fin L → ℕ) (ht : ∀ j,t j≤(2^d)^L)
    (hv : ∀ j,v j≤(2^d)^(L+1)) :
    (∏ j,max 1 (t j*(v j)^K)) ≤ 2^(L*(L+K*(L+1))*d) := by
  let E := L+K*(L+1)
  have one (j : Fin L) : max 1 (t j*(v j)^K) ≤ (2^d)^E := by
    apply max_le (Nat.one_le_iff_ne_zero.mpr (by positivity))
    calc t j*(v j)^K ≤ (2^d)^L*((2^d)^(L+1))^K :=
           Nat.mul_le_mul (ht j) (Nat.pow_le_pow_left (hv j) K)
         _ = (2^d)^E := by rw [←pow_mul (2^d) (L+1) K,←pow_add,Nat.mul_comm (L+1) K]
  calc
    _ ≤ ∏ _j : Fin L,(2^d)^E := prod_le_prod' (fun j _ ↦ one j)
    _ = ((2^d)^E)^L := by simp
    _ = 2^(L*(L+K*(L+1))*d) := by
      rw [←pow_mul,←pow_mul]
      congr 1
      dsimp [E]
      ring

end LogRank.MomentMenuBudget
