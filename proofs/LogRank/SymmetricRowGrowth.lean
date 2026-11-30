import proofs.LogRank.SymmetricLookup
import proofs.LogRank.TwoStepBarrier

/-! Restricting to the distinguished fiber recovers the original row words. -/

namespace LogRank.SymmetricLookup

open Matrix XorCoverProtocol
open scoped Pointwise

variable {X Y : Type*} [Fintype X] [Fintype Y]

abbrev rowCell (M : Matrix X Y ℤ) (A : Finset (Vertex X Y)) :=
  (pair M).submatrix (Subtype.val : A → Vertex X Y) id

theorem row_double_lower (M : Matrix X Y ℤ) (A : Finset (Vertex X Y)) (B : Finset X)
    (anchor : ∀ x ∈ B, (some x,none) ∈ A) (t : ℕ) :
    let U := insert 0 (rows (M.submatrix (Subtype.val : B → X) id))
    let P := insert 0 (rows (rowCell M A))
    ((t • U)+(t • U)).card ≤ ((t • P)+(t • P)).card := by
  classical
  let e : Row (Vertex X Y) →+ Row Y :=
    { toFun := fun v y ↦ v (none,some y)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let U := insert 0 (rows (M.submatrix (Subtype.val : B → X) id))
  let P := insert 0 (rows (rowCell M A))
  have sub : U ⊆ P.image e := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_insert_self _ _,e.map_zero⟩
    obtain ⟨x,rfl⟩ := (mem_rows _ _).mp hu
    let z : A := ⟨(some x.val,none),anchor _ x.property⟩
    refine Finset.mem_image.mpr ⟨rowBits (rowCell M A) z,Finset.mem_insert_of_mem ((mem_rows _ _).mpr ⟨z,rfl⟩),?_⟩
    funext y
    change rowBits (pair M) (some x.val,none) (none,some y) = rowBits M x.val y
    rw [pair_bits]
    simp [rowBits]
  change ((t • U)+(t • U)).card ≤ ((t • P)+(t • P)).card
  have inc : (2*t) • U ⊆ ((2*t) • P).image e := by
    rw [Finset.image_nsmul]
    exact Finset.nsmul_subset_nsmul_left sub
  have lim := (Finset.card_le_card inc).trans Finset.card_image_le
  simpa only [two_mul,add_nsmul] using lim

theorem row_cell_card (M : Matrix X Y ℤ) (A : Finset (Vertex X Y)) :
    (rows (rowCell M A)).card ≤ Fintype.card (Vertex X Y) := by
  have bound := TwoStepLookup.rows_le_labels (rowCell M A)
  rw [Fintype.card_coe] at bound
  exact bound.trans (Finset.card_le_univ A)

end LogRank.SymmetricLookup
