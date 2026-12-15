import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.Ring

namespace HollowTriple
open Matrix

/-- A three-product slice has the three diagonal linear forms as determinant factors. -/
theorem slice_det {R : Type*} [CommRing R] (b c : Matrix (Fin 3) (Fin 3) R) (l : Fin 3 → R) :
    (b * diagonal l * c.transpose).det = b.det * (l 0 * l 1 * l 2) * c.det := by
  simp [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three, mul_assoc]

/-- Exterior multiplication by the factor vector has that vector in its kernel. -/
theorem exterior_kernel {R : Type*} [CommRing R] (x y z : R) :
    (!![-y,x,0; -z,0,x; 0,-z,y] : Matrix (Fin 3) (Fin 3) R).mulVec ![x,y,z] = 0 := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

#print axioms slice_det
#print axioms exterior_kernel

def basis (i j : Fin 3) : Int := if i=j then 1 else 0

def quadraticNumerator (i j k : Fin 3) : Int :=
  (2:Int)^i.val * 2^j.val * 2^k.val + (-2:Int)^i.val * (-2)^j.val * (-2)^k.val -
    2 * basis 0 i * basis 0 j * basis 0 k

/-- Three rational products with denominator eight give the coefficient of degree two. -/
theorem quadratic_lift : ∀ i j k : Fin 3, quadraticNumerator i j k % 16 =
    (if i.val+j.val+k.val=2 then 8 else 0) := by decide

def collinearNumerator (i j k : Fin 3) : Int :=
  basis 0 i * (basis 0 j+2*basis 1 j) * (basis 0 k+2*basis 1 k) +
  basis 1 i * (basis 0 j+2*basis 2 j) * (basis 0 k+2*basis 2 k) +
  (-basis 0 i-basis 1 i+2*basis 2 i) * basis 0 j * basis 0 k

/-- Three rational products with denominator two give the five-entry collinear tensor. -/
theorem collinear_lift : ∀ i j k : Fin 3, collinearNumerator i j k % 4 =
    2 * (basis 2 i * basis 0 j * basis 0 k + basis 0 i * basis 1 j * basis 0 k +
      basis 0 i * basis 0 j * basis 1 k + basis 1 i * basis 2 j * basis 0 k +
      basis 1 i * basis 0 j * basis 2 k) := by decide

def dualNumerator (i j k : Fin 3) : Int :=
  2*basis 2 i*basis 2 j*basis 2 k +
    (basis 0 i+2*basis 1 i)*(basis 0 j+2*basis 1 j)*(basis 0 k+2*basis 1 k) -
    basis 0 i*basis 0 j*basis 0 k

/-- One ordinary product and one cancelling pair give the scalar and dual-number blocks. -/
theorem dual_lift : ∀ i j k : Fin 3, dualNumerator i j k % 4 =
    2 * (basis 2 i * basis 2 j * basis 2 k + basis 1 i * basis 0 j * basis 0 k +
      basis 0 i * basis 1 j * basis 0 k + basis 0 i * basis 0 j * basis 1 k) := by decide

#print axioms quadratic_lift
#print axioms collinear_lift
#print axioms dual_lift
end HollowTriple
