import proofs.PoissonConjecture.Canonical
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

noncomputable section
namespace Autoproofs.Poisson
open MvPolynomial Matrix

def first {R : Type*} [CommRing R] (x y z : R) : R :=
  let u := 1+x*y
  u^3*z+y^2*u*(3*u+1)

def second {R : Type*} [CommRing R] (x y z : R) : R :=
  let u := 1+x*y
  y+3*x*u^2*z+3*x*y^2*(3*u+1)

def third {R : Type*} [CommRing R] (x y z : R) : R := 2*x-3*x^2*y-x^3*z

def position (i : Fin 3) : Poly 3 := X (false,i)
def momentum (i : Fin 3) : Poly 3 := X (true,i)

def base : Fin 3 → Poly 3 :=
  ![first (position 0) (position 1) (position 2),
    second (position 0) (position 1) (position 2),
    third (position 0) (position 1) (position 2)]

def jac (i j : Fin 3) : Poly 3 := pderiv (false,j) (base i)

/-- The cofactor row is the cross product of the other two rows of the Jacobian. -/
def cofactorMomentum (a b : Fin 3) : Poly 3 :=
  (jac a 1 * jac b 2 - jac a 2 * jac b 1) * momentum 0 +
  (jac a 2 * jac b 0 - jac a 0 * jac b 2) * momentum 1 +
  (jac a 0 * jac b 1 - jac a 1 * jac b 0) * momentum 2

def cleared : Fin 3 → Poly 3 :=
  ![cofactorMomentum 1 2, cofactorMomentum 2 0, cofactorMomentum 0 1]

def lifted (i : Fin 3) : Poly 3 := C (-1/2 : ℂ) * cleared i

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

@[simp] theorem pderiv_two {σ R : Type*} [CommRing R] (i : σ) : pderiv i (2 : MvPolynomial σ R)=0 :=
  (pderiv i).map_natCast 2

@[simp] theorem pderiv_three {σ R : Type*} [CommRing R] (i : σ) : pderiv i (3 : MvPolynomial σ R)=0 :=
  (pderiv i).map_natCast 3

/-- Differentiate the displayed polynomials and normalize in the polynomial ring. -/
macro "expandJac" : tactic => `(tactic|
  (simp [jac,base,position,momentum,first,second,third,pderiv_mul,pderiv_pow,
    pderiv_X,Pi.single_apply] <;> ring))

theorem determinant : Matrix.det jac = (-2 : Poly 3) := by
  rw [Matrix.det_fin_three]
  expandJac

end Autoproofs.Poisson
