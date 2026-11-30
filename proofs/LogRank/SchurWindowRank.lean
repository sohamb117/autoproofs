import proofs.LogRank.FieldRankGadgets
import proofs.LogRank.IntegerRankReduction

/-! Eliminating an invertible sampled minor removes its full rank. The
residual lives on the original index sets, including all pivot labels. -/

namespace LogRank.SchurWindowRank

open Matrix

variable {X Y I K : Type*} [Field K] [Fintype I] [DecidableEq I]

abbrev pivot (M : Matrix X Y K) (i : I → X) (j : I → Y) := M.submatrix i j

noncomputable def residual (M : Matrix X Y K) (i : I → X) (j : I → Y) : Matrix X Y K :=
  M - (M.submatrix id j) * (pivot M i j)⁻¹ * (M.submatrix i id)

/-- Duplicate the anchors as a new block and eliminate that block by two
unit triangular transformations. Duplicating the rows and columns preserves
rank, including when either indexing function is initially arbitrary. -/
theorem rank_split [Fintype X] [Fintype Y] (M : Matrix X Y K) (i : I → X) (j : I → Y)
    (h : IsUnit (pivot M i j).det) : Fintype.card I + (residual M i j).rank = M.rank := by
  classical
  let P := pivot M i j
  let B := M.submatrix i id
  let C := M.submatrix id j
  let W := M-C*P⁻¹*B
  let S := fromBlocks P B C M
  let D := fromBlocks P (0 : Matrix I Y K) (0 : Matrix X I K) W
  let L := fromBlocks (1 : Matrix I I K) (0 : Matrix I X K) (C*P⁻¹) (1 : Matrix X X K)
  let U := fromBlocks (1 : Matrix I I K) (P⁻¹*B) (0 : Matrix Y I K) (1 : Matrix Y Y K)
  have unit : IsUnit P.det := h
  have factor : L*D*U = S := by
    simp only [L,D,U,S,W,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
      Matrix.one_mul,Matrix.mul_one,P.nonsing_inv_mul_cancel_right C unit,P.mul_nonsing_inv_cancel_left B unit,
      Matrix.mul_assoc,add_sub_cancel]
  have left : IsUnit L.det := by simp [L,det_fromBlocks_zero₁₂]
  have right : IsUnit U.det := by simp [U,det_fromBlocks_zero₂₁]
  have block_rank : S.rank = D.rank := by
    rw [← factor,Matrix.rank_mul_eq_left_of_isUnit_det U _ right,Matrix.rank_mul_eq_right_of_isUnit_det L _ left]
  have entire : S.rank = M.rank := by
    have dup : S = M.submatrix (Sum.elim i id) (Sum.elim j id) := by ext (a|x) (b|y) <;> rfl
    apply le_antisymm
    · rw [dup]
      exact IntegerRankReduction.submatrix_le M ..
    · exact IntegerRankReduction.submatrix_le S (Sum.inr : X → I ⊕ X) (Sum.inr : Y → I ⊕ Y)
  have full := P.rank_of_isUnit (P.isUnit_iff_isUnit_det.mpr unit)
  change Fintype.card I + W.rank = M.rank
  rw [← full,← FieldRankGadgets.rank_block_sum P W]
  exact block_rank.symm.trans entire

theorem rank_residual [Fintype X] [Fintype Y] (M : Matrix X Y K) (i : I → X) (j : I → Y)
    (h : IsUnit (pivot M i j).det) : (residual M i j).rank = M.rank - Fintype.card I := by
  have add := rank_split M i j h
  omega

/-- On a zero rectangle of the residual, the original entries factor
through the pivot index set. This implication needs no invertibility. -/
theorem zero_rectangle {S T : Type*} [Fintype S] [Fintype T]
    (M : Matrix X Y K) (i : I → X) (j : I → Y) (f : S → X) (g : T → Y)
    (zero : ∀ x y,residual M i j (f x) (g y) = 0) : (M.submatrix f g).rank ≤ Fintype.card I := by
  let A := (M.submatrix id j) * (pivot M i j)⁻¹
  let B := M.submatrix i id
  have rep : M.submatrix f g = (A.submatrix f id) * (B.submatrix id g) := by
    ext x y
    exact sub_eq_zero.mp (zero x y)
  rw [rep]
  exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_le_card_width _)

end LogRank.SchurWindowRank
