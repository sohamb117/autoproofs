import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! A Boolean completion with field-independent rank from a signed Boolean
factorization. The lower-right block is the original communication matrix. -/

namespace LogRank.FieldIndependent

open Matrix

variable {X Y S R : Type*} [DecidableEq S]

def pivot (R S : Type*) [Zero R] [One R] [DecidableEq S] : Matrix (S ⊕ S) (S ⊕ S) R :=
  fromBlocks (1 : Matrix S S R) 1 0 1

def completion [Zero R] [One R] (C : Matrix X S R) (P Q : Matrix S Y R)
    (M : Matrix X Y R) : Matrix ((S ⊕ S) ⊕ X) ((S ⊕ S) ⊕ Y) R :=
  fromBlocks (pivot R S) (fromRows P Q) (fromCols C 0) M

theorem original_block [Zero R] [One R] (C : Matrix X S R) (P Q : Matrix S Y R)
    (M : Matrix X Y R) : (completion C P Q M).submatrix Sum.inr Sum.inr = M := rfl

theorem pivot_det [CommRing R] [Fintype S] : (pivot R S).det = 1 := by
  simp [pivot, det_fromBlocks_zero₂₁]

def Binary {A B : Type*} (T : Matrix A B ℤ) : Prop := ∀ i j, T i j = 0 ∨ T i j = 1

theorem binary_completion {C : Matrix X S ℤ} {P Q : Matrix S Y ℤ} {M : Matrix X Y ℤ}
    (hC : Binary C) (hP : Binary P) (hQ : Binary Q) (hM : Binary M) :
    Binary (completion C P Q M) := by
  intro i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [completion, pivot, Matrix.one_apply] <;>
    first | exact hP _ _ | exact hQ _ _ | exact hC _ _ | exact hM _ _ | exact Or.symm (Classical.em _)

variable [Fintype X] [Fintype Y] [Fintype S]

theorem rank_completion {K : Type*} [Field K] (C : Matrix X S K) (P Q : Matrix S Y K)
    (M : Matrix X Y K) (hM : M = C * (P - Q)) :
    (completion C P Q M).rank = 2 * Fintype.card S := by
  classical
  let D := pivot K S
  let U := fromCols C (0 : Matrix X S K)
  let T := fromRows (P - Q) Q
  let L := fromRows D U
  let B := fromCols (1 : Matrix (S ⊕ S) (S ⊕ S) K) T
  have factor : L * B = completion C P Q M := by
    rw [show L * B = fromRows D U * fromCols 1 T from rfl, fromRows_mul_fromCols]
    simp [completion, D, U, T, pivot, fromBlocks_mul_fromRows, fromCols_mul_fromRows, hM]
  have upper := (rank_mul_le_left L B).trans (rank_le_card_width L)
  rw [factor] at upper
  let E := fromCols (1 : Matrix (S ⊕ S) (S ⊕ S) K) (0 : Matrix (S ⊕ S) X K)
  let F := fromRows (1 : Matrix (S ⊕ S) (S ⊕ S) K) (0 : Matrix Y (S ⊕ S) K)
  have select : (E * completion C P Q M) * F = D := by
    simp [E, F, D, completion, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  let D' := fromBlocks (1 : Matrix S S K) (-1) (0 : Matrix S S K) (1 : Matrix S S K)
  have inv : D * D' = 1 := by simp [D, D', pivot, fromBlocks_multiply, fromBlocks_one]
  have lowerD := rank_mul_le_left D D'
  rw [inv, rank_one] at lowerD
  have lower := (rank_mul_le_left (E * completion C P Q M) F).trans
    (rank_mul_le_right E (completion C P Q M))
  rw [select] at lower
  simpa [Fintype.card_sum, two_mul] using le_antisymm upper (lowerD.trans lower)

omit [Fintype X] [Fintype Y] [Fintype S] in
theorem cast_completion (K : Type*) [Field K] (C : Matrix X S ℤ) (P Q : Matrix S Y ℤ)
    (M : Matrix X Y ℤ) :
    (completion C P Q M).map (Int.castRingHom K) =
      completion (C.map (Int.castRingHom K)) (P.map (Int.castRingHom K))
        (Q.map (Int.castRingHom K)) (M.map (Int.castRingHom K)) := by
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [completion, pivot, Matrix.map_apply, Matrix.one_apply]

/-- An integer factorization gives the stated rank in every characteristic. -/
theorem rank_every_field (K : Type*) [Field K] (C : Matrix X S ℤ) (P Q : Matrix S Y ℤ)
    (M : Matrix X Y ℤ) (hM : M = C * (P - Q)) :
    ((completion C P Q M).map (Int.castRingHom K)).rank = 2 * Fintype.card S := by
  rw [cast_completion]
  apply rank_completion
  rw [hM]
  ext i j
  simp [Matrix.map_apply, Matrix.mul_apply, Matrix.sub_apply]

/-- Bob can send exactly rank-many field symbols to allow Alice to recover the matrix entry. -/
theorem one_way_field_symbols {K : Type*} [Field K] (A : Matrix X Y K) :
    ∃ (send : Y → Fin A.rank → K) (receive : X → (Fin A.rank → K) → K),
      ∀ i j, receive i (send j) = A i j := by
  let V := Submodule.span K (Set.range A.col)
  let b := Module.finBasisOfFinrankEq K V A.rank_eq_finrank_span_cols.symm
  let col (j : Y) : V := ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨fun j ↦ b.equivFun (col j), fun i v ↦ (b.equivFun.symm v : V).val i, ?_⟩
  intro i j
  change ((b.equivFun.symm (b.equivFun (col j)) : V) : (X → K)) i = A i j
  rw [LinearEquiv.symm_apply_apply]
  rfl

end LogRank.FieldIndependent
