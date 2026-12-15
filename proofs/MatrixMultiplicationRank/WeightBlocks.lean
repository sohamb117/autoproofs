import proofs.MatrixMultiplicationRank.StructuralDefect
import Mathlib.Tactic.Abel

namespace WeightBlocks

/-- In additive notation for a group of weights, the first two axis differences
fix the triple up to a common shift. The third difference follows from them. -/
theorem common_shift_iff {G : Type*} [AddCommGroup G] (x y z x' y' z' : G) :
    x-y=x'-y' ∧ y-z=y'-z' ↔ ∃ h, h+x=x' ∧ h+y=y' ∧ h+z=z' := by
  constructor
  · rintro ⟨hxy,hyz⟩
    use z'-z
    refine ⟨?_,?_,by abel⟩
    · calc
        z'-z+x = (x-y)+(y-z)+z' := by abel
        _ = (x'-y')+(y'-z')+z' := by rw [hxy,hyz]
        _ = x' := by abel
    · calc
        z'-z+y = (y-z)+z' := by abel
        _ = (y'-z')+z' := by rw [hyz]
        _ = y' := by abel
  · rintro ⟨h,rfl,rfl,rfl⟩
    constructor <;> abel

/-- At most one value on a three-element index can have multiplicity two or more. -/
theorem repeated_unique {G : Type*} [DecidableEq G] (f : Fin 3 → G) (a b : G)
    (ha : 2 ≤ (Finset.univ.filter (fun i => f i=a)).card)
    (hb : 2 ≤ (Finset.univ.filter (fun i => f i=b)).card) : a=b := by
  by_contra ne
  let u := Finset.univ.filter (fun i => f i=a)
  let v := Finset.univ.filter (fun i => f i=b)
  have dis : Disjoint u v := by
    apply Finset.disjoint_left.mpr
    intro i hu hv
    exact ne ((Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2)
  have le := Finset.card_le_card (show u ∪ v ⊆ Finset.univ from Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint dis,Finset.card_univ,Fintype.card_fin] at le
  change 2 ≤ u.card at ha
  change 2 ≤ v.card at hb
  omega

#print axioms common_shift_iff
#print axioms repeated_unique
end WeightBlocks
