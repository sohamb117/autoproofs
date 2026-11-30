import proofs.LogRank.VarianceBlockApprox

/-! On two disjoint changing groups, the supplied block decomposition
can require a square-root number of exceptional rows. This is a
sharpness example for the structural approximation of those blocks. -/

namespace LogRank.VarianceBlockSharpness

open Finset VarianceBlockApprox

abbrev Row (n t : ℕ) := Fin n ⊕ (Bool × Fin t)

def group {n t : ℕ} : Row n t→Option Bool
  | .inl _ => none
  | .inr (b,_) => some b

/-- Each changing group activates only its own coordinate. -/
def component {n t : ℕ} (i : Bool) (x : Row n t) : ℤ := if group x=some i then 1 else 0

theorem binary {n t : ℕ} (x : Row n t) : (∑ i : Bool,component i x)=0 ∨ (∑ i : Bool,component i x)=1 := by
  rcases x with a|⟨b,k⟩
  · simp [Fintype.sum_bool,component,group]
  · cases b <;> simp [Fintype.sum_bool,component,group]

private theorem bad_iff {n t : ℕ} (x y : Row n t) :
    Bad component x y ↔ (group x=some false ∧ group y=some true) ∨
      (group x=some true ∧ group y=some false) := by
  rcases x with a|⟨(_|_),k⟩ <;> rcases y with e|⟨(_|_),j⟩ <;>
    simp [Bad,Bool.exists_bool,component,group]

/-- The only bad ordered pairs join the two changing groups. -/
theorem pairs (n t : ℕ) : badPairs (component (n:=n) (t:=t))=2*t^2 := by
  classical
  have count (x : Row n t) : (neighbors component x).card=
      ∑ y : Row n t,if Bad component y x then (1:ℕ) else 0 := by
    simp [neighbors]
  have degree (x : Row n t) : (neighbors component x).card = if (group x).isSome then t else 0 := by
    rw [count,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]
    rcases x with u|⟨(_|_),v⟩ <;> simp [bad_iff,group]
  rw [badPairs,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [degree,group,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,
    ↓reduceIte,Finset.sum_const_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring

/-- For every anchor and every retained coordinate, all t members of
some changing group must be excluded. The number n of baseline copies
is arbitrary, so the B/N contribution can be arbitrarily small. -/
theorem exceptions {n t : ℕ} (anchor : Row n t) (i : Bool) (E : Finset (Row n t))
    (constant : ∀ x∉E,∀ j,j≠i → component j x=component j anchor) : t≤E.card := by
  classical
  have avail : ∃ b : Bool,∀ k : Fin t,component (!i) (Sum.inr (b,k) : Row n t) ≠ component (!i) anchor := by
    by_cases same : group anchor=some (!i)
    · exact ⟨i,fun _ ↦ by cases i <;> simp_all [component,group]⟩
    · refine ⟨!i,fun k ↦ ?_⟩
      change (if some (!i)=some (!i) then (1:ℤ) else 0)≠if group anchor=some (!i) then 1 else 0
      simp [same]
  obtain ⟨b,diff⟩ := avail
  have inside (k : Fin t) : (Sum.inr (b,k) : Row n t)∈E := by
    apply Classical.byContradiction
    intro outside
    exact diff k (constant (.inr (b,k)) outside (!i) (by cases i <;> decide))
  let code (k : Fin t) : E := ⟨.inr (b,k),inside k⟩
  have inject : Function.Injective code := by
    intro a b' eqn
    have raw : (Sum.inr (b,a) : Row n t)=Sum.inr (b,b') := congrArg Subtype.val eqn
    exact congrArg Prod.snd (Sum.inr.inj raw)
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective code inject

end LogRank.VarianceBlockSharpness
