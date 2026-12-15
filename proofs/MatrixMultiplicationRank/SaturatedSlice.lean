import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SaturatedSlice

open Matrix

variable {F m n p : Type*} [Field F] [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq n]

/-- On a saturated rectangular slice, every generalized inverse gives the same
    reciprocal diagonal when contracted with the two factor matrices. The left
    and right inverses witness full column rank and full row rank, respectively. -/
theorem inner_inverse_contraction
    (B : Matrix m n F) (C : Matrix n p F) (h : n → F) (hn : ∀ i, h i ≠ 0)
    (L : Matrix n m F) (Q : Matrix p n F) (G : Matrix p m F)
    (hL : L * B = 1) (hQ : C * Q = 1)
    (hG : (B * diagonal h * C) * G * (B * diagonal h * C) = B * diagonal h * C) :
    C * G * B = diagonal (fun i => (h i)⁻¹) := by
  let D := diagonal h
  have eqD : D * (C * G * B) * D = D := by
    calc
      _ = (L * B) * D * (C * G * B) * D * (C * Q) := by rw [hL, hQ, one_mul, mul_one]
      _ = L * ((B * D * C) * G * (B * D * C)) * Q := by simp only [Matrix.mul_assoc]
      _ = L * (B * D * C) * Q := by rw [hG]
      _ = (L * B) * D * (C * Q) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hL, hQ, one_mul, mul_one]
  ext i j
  have he : h i * (C * G * B) i j * h j = D i j := by
    simpa only [D, Matrix.mul_diagonal, Matrix.diagonal_mul] using
      congrArg (fun M : Matrix n n F => M i j) eqD
  calc
    _ = (h i)⁻¹ * (h i * (C * G * B) i j * h j) * (h j)⁻¹ := by
      field_simp [hn]
      ring
    _ = (h i)⁻¹ * D i j * (h j)⁻¹ := by rw [he]
    _ = _ := by
      by_cases ij : i = j
      · subst j
        simp [D, hn]
      · simp [D, Matrix.diagonal, ij]

/-- The observable rank of the rectangular slice alone guarantees that both
    one-sided inverses used above exist. -/
theorem rank_saturated_contraction
    (B : Matrix m n F) (C : Matrix n p F) (h : n → F) (hn : ∀ i, h i ≠ 0)
    (G : Matrix p m F) (hSat : (B * diagonal h * C).rank = Fintype.card n)
    (hG : (B * diagonal h * C) * G * (B * diagonal h * C) = B * diagonal h * C) :
    C * G * B = diagonal (fun i => (h i)⁻¹) := by
  classical
  have hB : B.rank = Fintype.card n := by
    apply le_antisymm B.rank_le_card_width
    rw [← hSat]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)
  have hC : C.rank = Fintype.card n := by
    apply le_antisymm C.rank_le_card_height
    rw [← hSat]
    exact rank_mul_le_right _ _
  have hBk : LinearMap.ker B.mulVecLin = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have eq := B.mulVecLin.finrank_range_add_finrank_ker
    change B.rank + _ = _ at eq
    rw [hB, Module.finrank_pi] at eq
    omega
  have hCr : LinearMap.range C.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa only [Module.finrank_pi] using hC
  obtain ⟨L, hL⟩ := B.mulVecLin.exists_leftInverse_of_injective hBk
  obtain ⟨Q, hQ⟩ := C.mulVecLin.exists_rightInverse_of_surjective hCr
  apply inner_inverse_contraction B C h hn (LinearMap.toMatrix' L) (LinearMap.toMatrix' Q) G _ _ hG
  · have eq := congrArg (fun f : (n → F) →ₗ[F] (n → F) => LinearMap.toMatrix' f) hL
    simpa only [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] using eq
  · have eq := congrArg (fun f : (n → F) →ₗ[F] (n → F) => LinearMap.toMatrix' f) hQ
    simpa only [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] using eq

/-- For an invertible square slice the diagonal reciprocity follows just from
    invertibility of the slice itself. -/
theorem square_contraction
    (B C : Matrix n n F) (h : n → F) (hn : ∀ i, h i ≠ 0)
    (hS : IsUnit (B * diagonal h * C).det) :
    C * (B * diagonal h * C)⁻¹ * B = diagonal (fun i => (h i)⁻¹) := by
  have hp := hS
  simp only [Matrix.det_mul] at hp
  have hb := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hp)
  have hc := isUnit_of_mul_isUnit_right hp
  apply inner_inverse_contraction B C h hn B⁻¹ C⁻¹ _ (B.nonsing_inv_mul hb) (C.mul_nonsing_inv hc)
  rw [Matrix.mul_nonsing_inv _ hS, one_mul]

theorem square_diagonal
    (B C : Matrix n n F) (h : n → F) (hn : ∀ i, h i ≠ 0)
    (hS : IsUnit (B * diagonal h * C).det) (i : n) :
    (C * (B * diagonal h * C)⁻¹ * B) i i = 1 / h i := by
  rw [square_contraction B C h hn hS]
  simp

#print axioms inner_inverse_contraction
#print axioms rank_saturated_contraction
#print axioms square_contraction
#print axioms square_diagonal

end SaturatedSlice
