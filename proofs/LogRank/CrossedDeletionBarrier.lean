import proofs.LogRank.CrossedDistance
import proofs.LogRank.CrossedHigherRanks
import proofs.LogRank.ProductRankDeletion
import proofs.LogRank.CrossedLookupEscape

/-! Above-threshold two-sided product growth and large minimum support
can persist under simultaneous arbitrary label deletions in crossed lookup. -/

namespace LogRank.CrossedDeletionBarrier

open Finset Matrix Submodule HigherSignMoments CubeSliceCount
open CrossedCubeMoments (crossed)
open CrossedDistance (binaryMatrix)

noncomputable section

abbrev Rows (n : ℕ) := Fin n × (Fin n → Bool)
abbrev Cols (n : ℕ) := (Fin n → Bool) × Fin n

private theorem rows_kept {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (A : Matrix X Y ℝ) (P : Finset X) (h : ℕ)
    (dist : ∀ v∈span ℝ (Set.range A.transpose.row),v≠0 → h≤(support v).card)
    (few : (univ \ P).card<h) : (A.submatrix (Subtype.val : P→X) id).rank=A.rank :=
  (Matrix.rank_transpose (A.submatrix (Subtype.val : P→X) id)).symm.trans
    ((ProductRankDeletion.columns A.transpose P h dist few).trans (Matrix.rank_transpose A))

/-- Over both types of inputs, a small deletion relative to the
minimum supports of the two row spans preserves ordinary rank. -/
theorem binary_stability {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : Matrix X Y ℝ) (P : Finset X) (Q : Finset Y) (s : ℕ)
    (dist : (∀ v∈span ℝ (Set.range A.row),v≠0 → s≤(support v).card) ∧
      (∀ v∈span ℝ (Set.range A.transpose.row),v≠0 → s≤(support v).card))
    (fewRows : (univ \ P).card<s) (fewCols : (univ \ Q).card<s) :
    (A.submatrix (Subtype.val : P→X) (Subtype.val : Q→Y)).rank=A.rank :=
  ProductRankDeletion.both A _ _ (rows_kept A P s dist.2 fewRows)
    (ProductRankDeletion.columns A Q s dist.1 fewCols)

/-- Products in both orientations and all degrees through L+1 retain
their exact ranks. The row and column deletions are chosen arbitrarily and
may both be nonempty. -/
theorem stable (n L : ℕ) (P : Finset (Rows n)) (Q : Finset (Cols n))
    (fewRows : (univ \ P).card<2^(n-(L+1))) (fewCols : (univ \ Q).card<2^(n-(L+1))) :
    let B := (binaryMatrix n).submatrix (Subtype.val : P→_) (Subtype.val : Q→_)
    let S := crossed (Fin n)
    let A := S.submatrix (Subtype.val : P→_) (Subtype.val : Q→_)
    B.rank=(binaryMatrix n).rank ∧ ∀ j,j≤L+1 →
      (raw A j).rank=(raw S j).rank ∧ (raw A.transpose j).rank=(raw S.transpose j).rank := by
  classical
  let S := crossed (Fin n)
  have bound (j : ℕ) (le : j≤L+1) : 2^(n-(L+1)) ≤ 2^(n-j) :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have row1 := fewRows.trans_le (bound 1 (by omega))
  have col1 := fewCols.trans_le (bound 1 (by omega))
  have one := CrossedDistance.products n 1
  have r1 := rows_kept S P _ (fun v hv ↦ one.2 v (ProductRankDeletion.one S.transpose ▸ hv)) row1
  have c1 := rows_kept S.transpose Q _ (fun v hv ↦ one.1 v (ProductRankDeletion.one S ▸ hv)) col1
  refine ⟨binary_stability (binaryMatrix n) P Q _ (CrossedDistance.ordinary n) row1 col1,?_⟩
  intro j le
  have pair := CrossedDistance.products n j
  exact ⟨ProductRankDeletion.raw_both S _ _ j r1
    (ProductRankDeletion.columns (raw S j) Q _ pair.1 (fewCols.trans_le (bound j le))),
    ProductRankDeletion.raw_both S.transpose _ _ j c1
    (ProductRankDeletion.columns (raw S.transpose j) P _ pair.2 (fewRows.trans_le (bound j le)))⟩

/-- Strict K-fold growth persists on every one of the same deletion
rectangles, at every tested degree in both orientations. -/
theorem fast (n K L : ℕ) (large : (K+1)*(L+1)≤n) (P : Finset (Rows n)) (Q : Finset (Cols n))
    (fewRows : (univ \ P).card<2^(n-(L+1))) (fewCols : (univ \ Q).card<2^(n-(L+1)))
    (j : ℕ) (start : 1≤j) (last : j≤L) :
    let A := (crossed (Fin n)).submatrix (Subtype.val : P→_) (Subtype.val : Q→_)
    K*(raw A j).rank<(raw A (j+1)).rank ∧ K*(raw A.transpose j).rank<(raw A.transpose (j+1)).rank := by
  have same := (stable n L P Q fewRows fewCols).2
  have first := same j (by omega)
  have second := same (j+1) (by omega)
  simpa only [first.1,first.2,second.1,second.2] using (show
    K*(raw (crossed (Fin n)) j).rank<(raw (crossed (Fin n)) (j+1)).rank ∧
    K*(raw (crossed (Fin n)).transpose j).rank<(raw (crossed (Fin n)).transpose (j+1)).rank
    from CrossedHigherRanks.fast n K L large j start last)

end
end LogRank.CrossedDeletionBarrier
