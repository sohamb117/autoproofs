import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace SixTerms
open Matrix
variable {F : Type*} [Field F]
def skew (x y z : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![0,z,-y],![-z,0,x],![y,-x,0]]

theorem skew_factors (x y z : F) :
    ∃ u v s t : Fin 3 → F, ∀ i j, skew x y z i j = u i*v j + s i*t j := by
  by_cases hz : z=0
  · subst z
    refine ⟨![0,0,1],![y,-x,0],![-y,x,0],![0,0,1],?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [skew]
  · refine ⟨![0,-z,y],![1,0,-x/z],![z,0,-x],![0,1,-y/z],?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [skew] <;> field_simp <;> ring

theorem koszul_simple {I J : Type*} (x y z : F) (b : I → F) (c : J → F)
    (row : Fin 11 → Fin 3 × I) (col : Fin 11 → Fin 3 × J) :
    ∃ u v s t : Fin 11 → F, ∀ i j, skew x y z (row i).1 (col j).1 * b (row i).2 * c (col j).2 =
      u i * v j + s i * t j := by
  obtain ⟨u,v,s,t,h⟩ := skew_factors x y z
  refine ⟨fun i => u (row i).1*b (row i).2, fun j => v (col j).1*c (col j).2,
          fun i => s (row i).1*b (row i).2, fun j => t (col j).1*c (col j).2,?_⟩
  intro i j
  rw [h]
  ring

theorem ten_terms_det_zero (U V S T : Fin 5 → Fin 11 → F) :
    Matrix.det (fun i j => ∑ h : Fin 5, (U h i * V h j + S h i * T h j)) = 0 := by
  let X : Matrix (Fin 11) (Fin 11) F := fun i => ![U 0 i,S 0 i,U 1 i,S 1 i,U 2 i,S 2 i,U 3 i,S 3 i,U 4 i,S 4 i,0]
  let Y : Matrix (Fin 11) (Fin 11) F := fun i j => ![V 0 j,T 0 j,V 1 j,T 1 j,V 2 j,T 2 j,V 3 j,T 3 j,V 4 j,T 4 j,0] i
  have h : (fun i j => ∑ h : Fin 5, (U h i * V h j + S h i * T h j)) = X*Y := by
    funext i j
    simp [X,Y,Matrix.mul_apply,Fin.sum_univ_succ]
    ring
  rw [h, Matrix.det_mul, Matrix.det_eq_zero_of_column_eq_zero (A := X) 10]
  · simp
  · intro i
    simp [X]

theorem koszul_five {I J : Type*} (x y z : Fin 5 → F) (b : Fin 5 → I → F) (c : Fin 5 → J → F)
    (row : Fin 11 → Fin 3 × I) (col : Fin 11 → Fin 3 × J) :
    Matrix.det (fun i j => ∑ h : Fin 5,
      skew (x h) (y h) (z h) (row i).1 (col j).1 * b h (row i).2 * c h (col j).2) = 0 := by
  choose U V S T h using fun k => koszul_simple (x k) (y k) (z k) (b k) (c k) row col
  simp only [h]
  exact ten_terms_det_zero U V S T

#print axioms koszul_five
end SixTerms
