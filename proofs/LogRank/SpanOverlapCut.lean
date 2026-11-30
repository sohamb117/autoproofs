import proofs.LogRank.RankWidthDrop

/-! The dimension shared by two spans of rows or columns decreases when
either label set is restricted. This lets a global overlap bound control
all descendants of a communication rectangle. -/

namespace LogRank.SpanOverlapCut

open Matrix Submodule Module RankWidthDrop RankCutProtocol

variable {X Y K : Type*} [Field K] [Fintype X] [Fintype Y]

noncomputable abbrev rowRank (M : Matrix X Y K) (P : Finset X) := blockRank M P Finset.univ
noncomputable abbrev colRank (M : Matrix X Y K) (Q : Finset Y) := blockRank M Finset.univ Q

private def rowSpan (M : Matrix X Y K) (P : Finset X) : Submodule K (Y → K) :=
  span K (M.row '' (P : Set X))

private def allLabels (D : Type*) [Fintype D] : ↥(Finset.univ : Finset D) ≃ D :=
  ⟨Subtype.val,fun x ↦ ⟨x,Finset.mem_univ _⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩

omit [Fintype X] in
private theorem rowRank_eq (M : Matrix X Y K) (P : Finset X) : rowRank M P = finrank K (rowSpan M P) := by
  let A := M.submatrix (Subtype.val : P → X) id
  have rank : rowRank M P = A.rank := A.rank_submatrix (Equiv.refl P) (allLabels Y)
  rw [rank,A.rank_eq_finrank_span_row]
  have vectors : Set.range A.row = M.row '' (P : Set X) := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(⟨x,hx⟩ : P),rfl⟩
  rw [vectors,rowSpan]

private theorem finrank_rowSpan_univ (M : Matrix X Y K) : finrank K (rowSpan M Finset.univ) = M.rank :=
  (rowRank_eq M Finset.univ).symm.trans (M.rank_submatrix (allLabels X) (allLabels Y))

omit [Fintype X] [Fintype Y] in
private theorem rowSpan_mono (M : Matrix X Y K) {A B : Finset X} (AB : A ⊆ B) : rowSpan M A ≤ rowSpan M B :=
  span_mono (Set.image_mono AB)

omit [Fintype X] [Fintype Y] in
private theorem rowSpan_union [DecidableEq X] (M : Matrix X Y K) (A B : Finset X) :
    rowSpan M (A ∪ B) = rowSpan M A ⊔ rowSpan M B := by
  simp only [rowSpan,Finset.coe_union,Set.image_union,Submodule.span_union]

/-- A global bound on overlap between the two row spans applies to every
restriction of the row set. All ranks use the entire column set. -/
theorem rows [DecidableEq X] (M : Matrix X Y K) (U : Finset X) (w : ℕ)
    (overlap : rowRank M U + rowRank M (Finset.univ \ U) ≤ M.rank+w) (P : Finset X) :
    rowRank M (P ∩ U) + rowRank M (P \ (P ∩ U)) ≤ rowRank M P+w := by
  let A := P ∩ U
  let B := P \ (P ∩ U)
  let V := Finset.univ \ U
  have global_union : U ∪ V = Finset.univ := by ext x; simp [V]
  have local_union : A ∪ B = P := by ext x; simp [A,B]; tauto
  have BV : B ⊆ V := by intro x hx; simp [B,V] at hx ⊢; exact hx.2
  have inc : rowSpan M A ⊓ rowSpan M B ≤ rowSpan M U ⊓ rowSpan M V :=
    inf_le_inf (rowSpan_mono M Finset.inter_subset_right) (rowSpan_mono M BV)
  have global_dim := Submodule.finrank_sup_add_finrank_inf_eq (rowSpan M U) (rowSpan M V)
  have local_dim := Submodule.finrank_sup_add_finrank_inf_eq (rowSpan M A) (rowSpan M B)
  rw [← rowSpan_union,global_union,finrank_rowSpan_univ] at global_dim
  rw [← rowSpan_union,local_union] at local_dim
  have mono := Submodule.finrank_mono inc
  change rowRank M U + rowRank M V ≤ M.rank + w at overlap
  change rowRank M A + rowRank M B ≤ rowRank M P + w
  simp only [rowRank_eq] at overlap ⊢
  omega

omit [Fintype Y] in
private theorem transpose_rowRank (M : Matrix X Y K) (Q : Finset Y) : rowRank M.transpose Q = colRank M Q :=
  (sectionMatrix M Finset.univ Q).rank_transpose

/-- The column version follows by transposition. -/
theorem cols [DecidableEq Y] (M : Matrix X Y K) (U : Finset Y) (w : ℕ)
    (overlap : colRank M U + colRank M (Finset.univ \ U) ≤ M.rank+w) (Q : Finset Y) :
    colRank M (Q ∩ U) + colRank M (Q \ (Q ∩ U)) ≤ colRank M Q+w := by
  have global : rowRank M.transpose U + rowRank M.transpose (Finset.univ \ U) ≤ M.transpose.rank+w := by
    simpa only [transpose_rowRank,Matrix.rank_transpose] using overlap
  simpa only [transpose_rowRank] using rows M.transpose U w global Q

end LogRank.SpanOverlapCut
