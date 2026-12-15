import proofs.LogRank.RankWidthDrop

/-! Frobenius's rank inequality for row and column restrictions.  The two
row sets and the two column sets may overlap, and need not cover the ambient
rectangle. -/

namespace LogRank.OneSidedCutRank

open Matrix Submodule Module RankWidthDrop RankCutProtocol

variable {K X Y : Type*} [Field K]

private theorem restriction_inequality {E F : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [AddCommGroup F] [Module K F]
    (f : E →ₗ[K] F) {U W : Submodule K E} (hUW : U ≤ W) :
    finrank K U + finrank K (W.map f) ≤ finrank K W + finrank K (U.map f) := by
  let lift : LinearMap.ker (f.domRestrict U) →ₗ[K] LinearMap.ker (f.domRestrict W) :=
    { toFun := fun u ↦ ⟨⟨u.val.val,hUW u.val.property⟩, u.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have ker_le := LinearMap.finrank_le_finrank_of_injective (f := lift)
    (fun _ _ he ↦ Subtype.ext (Subtype.ext (congrArg (fun v ↦ v.val.val) he)))
  have rU := (f.domRestrict U).finrank_range_add_finrank_ker
  have rW := (f.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at rU rW
  omega

private theorem one_corner (M : Matrix X Y K) (P : Finset X) (Q : Finset Y)
    {R : Finset X} {S : Finset Y} (hR : R ⊆ P) (hS : S ⊆ Q) :
    blockRank M R Q + blockRank M P S ≤ blockRank M P Q + blockRank M R S := by
  let restrictCol : (Q → K) →ₗ[K] (S → K) :=
    { toFun := fun v y ↦ v ⟨y.val,hS y.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let rows (Z : Finset X) (C : Finset Y) := span K (Set.range (sectionMatrix M Z C).row)
  have restricted (Z : Finset X) : (rows Z Q).map restrictCol = rows Z S := by
    unfold rows
    rw [Submodule.map_span,← Set.range_comp]
    rfl
  have inc : rows R Q ≤ rows P Q := by
    apply span_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨(⟨x.val,hR x.property⟩ : P),rfl⟩
  have bound := restriction_inequality restrictCol inc
  rw [restricted,restricted] at bound
  simpa only [blockRank,Matrix.rank_eq_finrank_span_row,rows] using bound

/-- The sum of two diagonal ranks is bounded by the ambient rank plus the
smaller of the two cross ranks, even for overlapping choices of labels. -/
theorem diagonals (M : Matrix X Y K) (P : Finset X) (Q : Finset Y)
    {L R : Finset X} {S T : Finset Y}
    (hL : L ⊆ P) (hR : R ⊆ P) (hS : S ⊆ Q) (hT : T ⊆ Q) :
    blockRank M L S + blockRank M R T ≤ blockRank M P Q + min (blockRank M L T) (blockRank M R S) := by
  have a := rank_mono M hL (Finset.Subset.refl S)
  have b := rank_mono M (Finset.Subset.refl R) hT
  have c := rank_mono M (Finset.Subset.refl L) hS
  have d := rank_mono M hR (Finset.Subset.refl T)
  have e := one_corner M P Q hR hS
  have f := one_corner M P Q hL hT
  omega

/-- Complementary halves of a rectangle, in the notation of rank recursion. -/
theorem cut [DecidableEq X] [DecidableEq Y] (M : Matrix X Y K) (P : Finset X) (Q : Finset Y)
    (L : Finset X) (S : Finset Y) (hL : L ⊆ P) (hS : S ⊆ Q) :
    blockRank M L S + blockRank M (P \ L) (Q \ S) ≤ blockRank M P Q +
      min (blockRank M L (Q \ S)) (blockRank M (P \ L) S) :=
  diagonals M P Q hL Finset.sdiff_subset hS Finset.sdiff_subset

end LogRank.OneSidedCutRank
