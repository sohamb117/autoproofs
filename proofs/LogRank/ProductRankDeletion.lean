import proofs.LogRank.MomentCodeDistance
import proofs.LogRank.HigherSignMoments

/-! Sufficient distance on each side makes both ordinary rank and all
the specified product ranks invariant under simultaneous deletions. -/

namespace LogRank.ProductRankDeletion

open Finset Matrix Submodule HigherSignMoments

noncomputable section

variable {X Y Z W : Type*}

/-- A row code of minimum support at least h survives a deletion of
fewer than h columns. -/
theorem columns [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : Matrix X Y ℝ) (Q : Finset Y) (h : ℕ)
    (dist : ∀ v∈span ℝ (Set.range A.row), v≠0 → h≤(CubeSliceCount.support v).card)
    (few : (univ \ Q).card<h) : (A.submatrix id (Subtype.val : Q→Y)).rank=A.rank := by
  classical
  let V := span ℝ (Set.range A.row)
  let f := (LinearMap.funLeft ℝ ℝ (Subtype.val : Q→Y)).domRestrict V
  have inject : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro v hv
    have vanish : ∀ y : Q,v.val y.val=0 := fun y ↦ congrFun (LinearMap.mem_ker.mp hv) y
    have zero : v.val=0 := by
      by_contra nonzero
      have sub : CubeSliceCount.support v.val ⊆ univ \ Q := by
        intro y hy
        apply mem_sdiff.mpr ⟨mem_univ _,?_⟩
        intro member
        exact (mem_filter.mp hy).2 (vanish ⟨y,member⟩)
      exact (not_lt_of_ge ((dist _ v.property nonzero).trans (card_le_card sub))) few
    exact Subtype.ext zero
  have image : LinearMap.range f=span ℝ (Set.range (A.submatrix id (Subtype.val : Q→Y)).row) := by
    rw [LinearMap.range_domRestrict]
    change (span ℝ (Set.range A.row)).map _=_
    rw [Submodule.map_span,←Set.range_comp]
    rfl
  rw [Matrix.rank_eq_finrank_span_row,←image,LinearMap.finrank_range_of_inj inject]
  exact A.rank_eq_finrank_span_row.symm

/-- Full rank on retained rows implies identical row spans on the
original columns. -/
theorem span_kept [Fintype X] [Fintype Y] [Fintype Z] (A : Matrix X Y ℝ) (f : Z→X)
    (same : (A.submatrix f id).rank=A.rank) :
    span ℝ (Set.range (A.submatrix f id).row)=span ℝ (Set.range A.row) := by
  classical
  apply eq_of_le_of_finrank_le
  · apply span_mono
    rintro _ ⟨z,rfl⟩
    exact ⟨f z,rfl⟩
  · simpa only [←Matrix.rank_eq_finrank_span_row] using same.ge

/-- Restrict two equal row spans to the same column labels. -/
theorem map_span (A : Matrix X Y ℝ) (B : Matrix Z Y ℝ) (g : W→Y)
    (same : span ℝ (Set.range A.row) = span ℝ (Set.range B.row)) :
    span ℝ (Set.range (A.submatrix id g).row)=span ℝ (Set.range (B.submatrix id g).row) := by
  have eqn := congrArg (Submodule.map (LinearMap.funLeft ℝ ℝ g)) same
  simpa only [Submodule.map_span,←Set.range_comp] using eqn

/-- If deleting rows keeps ordinary rank, and deleting columns keeps
degree-d rank, doing both at once also keeps degree-d rank. -/
theorem raw_both [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (A : Matrix X Y ℝ) (f : Z→X) (g : W→Y) (d : ℕ)
    (rows : (A.submatrix f id).rank=A.rank)
    (cols : ((raw A d).submatrix id g).rank=(raw A d).rank) :
    (raw (A.submatrix f g) d).rank=(raw A d).rank := by
  have same := map_span (A.submatrix f id) A g (span_kept A f rows)
  exact (rank_of_row_span (A.submatrix f g) (A.submatrix id g) same d).trans cols

/-- Ordinary rank is invariant under simultaneous deletions whenever
deleting each side separately preserves rank. -/
theorem both [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (A : Matrix X Y ℝ) (f : Z→X) (g : W→Y)
    (rows : (A.submatrix f id).rank=A.rank) (cols : (A.submatrix id g).rank=A.rank) :
    (A.submatrix f g).rank=A.rank := by
  have same := map_span (A.submatrix f id) A g (span_kept A f rows)
  change span ℝ (Set.range (A.submatrix f g).row) = span ℝ (Set.range (A.submatrix id g).row) at same
  rw [(A.submatrix f g).rank_eq_finrank_span_row,same,←(A.submatrix id g).rank_eq_finrank_span_row,cols]

/-- Raw degree one spans precisely the rows of the original matrix. -/
theorem one (A : Matrix X Y ℝ) :
    span ℝ (Set.range A.row) = productSpace A 1 := by
  change span ℝ _=span ℝ _
  apply congrArg (span ℝ)
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨fun _ ↦ x,by ext y; simp [raw,Matrix.row]⟩
  · rintro ⟨w,rfl⟩
    exact ⟨w 0,by ext y; simp [raw,Matrix.row]⟩

end
end LogRank.ProductRankDeletion
