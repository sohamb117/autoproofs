import proofs.LogRank.FoldMatchCount
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Coordinates for real symmetric zero-diagonal matrices. -/

namespace LogRank.QuadraticPairIndices

open Finset Matrix

abbrev Pair (I : Type*) [LinearOrder I] := {p : I × I // p.1 < p.2}

theorem card_pair (I : Type*) [Fintype I] [LinearOrder I] :
    Fintype.card (Pair I) = (Fintype.card I).choose 2 := by
  classical
  let S := FoldMatchCount.pairs (univ : Finset I)
  have mem (p : I × I) : p ∈ S ↔ p.1 < p.2 := by
    simp only [S,FoldMatchCount.pairs,mem_filter,mem_offDiag,mem_univ,true_and]
    exact ⟨And.right,fun h ↦ ⟨h.ne,h⟩⟩
  let ident : Pair I ≃ S :=
    ⟨fun p ↦ ⟨p.val,(mem p.val).mpr p.property⟩,
     fun p ↦ ⟨p.val,(mem p.val).mp p.property⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
  have doubled := FoldMatchCount.twice_card_pairs (univ : Finset I)
  change 2 * S.card = _ at doubled
  rw [card_univ] at doubled
  rw [Fintype.card_congr ident,Fintype.card_coe,Nat.choose_two_right,← doubled]
  omega

def coeffSpace (I : Type*) : Submodule ℝ (Matrix I I ℝ) where
  carrier := {z | (∀ i,z i i = 0) ∧ (∀ i j,z i j = z j i)}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨da,sa⟩ ⟨db,sb⟩
    exact ⟨fun i ↦ by simp [Matrix.add_apply,da,db], fun i j ↦ congrArg₂ (·+·) (sa i j) (sb i j)⟩
  smul_mem' := by
    rintro c a ⟨da,sa⟩
    exact ⟨fun i ↦ by simp [Matrix.smul_apply,da],fun i j ↦ congrArg (c*·) (sa i j)⟩

private def extend {I : Type*} [LinearOrder I] (v : Pair I → ℝ) : Matrix I I ℝ :=
  fun i j ↦ if h : i < j then v ⟨(i,j),h⟩ else if g : j < i then v ⟨(j,i),g⟩ else 0

/-- Reading the strict upper triangle is a linear equivalence. -/
noncomputable def equiv (I : Type*) [LinearOrder I] : coeffSpace I ≃ₗ[ℝ] (Pair I → ℝ) where
  toFun z := fun p ↦ z.val p.val.1 p.val.2
  invFun v := ⟨extend v,fun i ↦ by simp [extend],fun i j ↦ by
    rcases lt_trichotomy i j with h|h|h
    · simp [extend,h,not_lt_of_ge h.le]
    · subst j; rfl
    · simp [extend,h,not_lt_of_ge h.le]⟩
  left_inv z := by
    apply Subtype.ext
    ext i j
    rcases lt_trichotomy i j with h|h|h
    · simp [extend,h]
    · subst j; simp [extend,z.property.1]
    · simp [extend,h,not_lt_of_ge h.le,z.property.2 j i]
  right_inv v := by
    funext p
    simp [extend,p.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_forms (I : Type*) [Fintype I] [LinearOrder I] :
    Module.finrank ℝ (coeffSpace I) = (Fintype.card I).choose 2 :=
  (equiv I).finrank_eq.trans ((Module.finrank_pi ℝ).trans (card_pair I))

theorem finrank_coeffSpace (r : ℕ) :
    Module.finrank ℝ (coeffSpace (Fin r)) = r.choose 2 := by
  simpa using finrank_forms (Fin r)

end LogRank.QuadraticPairIndices
