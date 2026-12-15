import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Diagonal

namespace ThreeProductCore

open Matrix
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Slices of a tensor with at most n decomposable summands admit common
left and right factors and a diagonal middle factor. They satisfy the
adjugate commutation equations even when the selected slice is singular. -/
theorem strassen_slice (B C : Matrix n n R) (a b c : n → R) :
    (B * diagonal a * C) * (B * diagonal b * C).adjugate * (B * diagonal c * C) =
    (B * diagonal c * C) * (B * diagonal b * C).adjugate * (B * diagonal a * C) := by
  simp only [Matrix.adjugate_mul_distrib]
  calc
    _ = B * (diagonal a * (C * C.adjugate) * (diagonal b).adjugate *
             (B.adjugate * B) * diagonal c) * C := by simp only [mul_assoc]
    _ = (C.det * B.det) • (B * (diagonal a * (diagonal b).adjugate * diagonal c) * C) := by
      rw [Matrix.mul_adjugate, Matrix.adjugate_mul]
      simp [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]
    _ = (C.det * B.det) • (B * (diagonal c * (diagonal b).adjugate * diagonal a) * C) := by
      congr 3
      simp [Matrix.adjugate_diagonal, Matrix.diagonal_mul_diagonal, mul_comm, mul_assoc, mul_left_comm]
    _ = B * (diagonal c * (C * C.adjugate) * (diagonal b).adjugate *
             (B.adjugate * B) * diagonal a) * C := by
      rw [Matrix.mul_adjugate, Matrix.adjugate_mul]
      simp [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]
    _ = _ := by simp only [mul_assoc]

#print axioms strassen_slice
end ThreeProductCore
