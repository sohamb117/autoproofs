import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
namespace SixOrdinary
open Matrix
variable {R : Type*} [CommRing R]
theorem five_terms_det_zero (U V : Fin 5 → Fin 6 → R) :
    (Matrix.det (fun i j => ∑ t : Fin 5, U t i * V t j)) = 0 := by
  let X : Matrix (Fin 6) (Fin 6) R := fun i => ![U 0 i,U 1 i,U 2 i,U 3 i,U 4 i,0]
  let Y : Matrix (Fin 6) (Fin 6) R := fun i j => ![V 0 j,V 1 j,V 2 j,V 3 j,V 4 j,0] i
  have heq : (fun i j => ∑ t : Fin 5, U t i * V t j) = X * Y := by
    funext i j
    simp [X,Y,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [heq, Matrix.det_mul, Matrix.det_eq_zero_of_column_eq_zero (A := X) 5]
  · simp
  · intro i
    simp [X]

theorem six_full_forbids_five [IsDomain R] (A B : Matrix (Fin 6) (Fin 6) R)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    ¬ ∃ U V : Fin 5 → Fin 6 → R, A*B.transpose = fun i j => ∑ t : Fin 5, U t i*V t j := by
  rintro ⟨U,V,h⟩
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_transpose,five_terms_det_zero] at e
  exact (mul_ne_zero ha hb) e
#print axioms six_full_forbids_five
end SixOrdinary
