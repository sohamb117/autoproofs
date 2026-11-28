import proofs.PoissonConjecture.KellerMap
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.LinearAlgebra.Matrix.Adjugate

noncomputable section
namespace Autoproofs.Poisson
open MvPolynomial Matrix Finset

private def weights (i k : Fin 3) : Poly 3 := (Matrix.adjugate jac) k i
private def linearMomentum (i : Fin 3) : Poly 3 := ∑ k, weights i k * momentum k

private theorem cleared_eq (i : Fin 3) : cleared i = linearMomentum i := by
  fin_cases i <;>
    simp [cleared,cofactorMomentum,linearMomentum,weights,adjugate_fin_three,Fin.sum_univ_succ] <;> ring

private theorem base_free (j r : Fin 3) : pderiv (true,r) (base j)=0 := by
  fin_cases j <;> simp [base,first,second,third,position,pderiv_mul,pderiv_pow,Pi.single_apply]

private theorem jac_free (j k r : Fin 3) : pderiv (true,r) (jac j k)=0 := by
  fin_cases j <;> fin_cases k <;>
    simp [jac,base,first,second,third,position,pderiv_mul,pderiv_pow,Pi.single_apply]

private theorem weight_free (i k r : Fin 3) : pderiv (true,r) (weights i k)=0 := by
  fin_cases i <;> fin_cases k <;> simp [weights,adjugate_fin_three,pderiv_mul,jac_free]

private theorem momentum_deriv (i r : Fin 3) :
    pderiv (true,r) (linearMomentum i) = weights i r := by
  classical
  simp [linearMomentum,pderiv_mul,weight_free,momentum,pderiv_X,Pi.single_apply]

private theorem position_deriv (i r : Fin 3) :
    pderiv (false,r) (linearMomentum i) =
      ∑ k : Fin 3, pderiv (false,r) (weights i k) * momentum k := by
  simp [linearMomentum,pderiv_mul,momentum,pderiv_X,Pi.single_apply,mul_comm]

private def commutatorCoeff (i j k : Fin 3) : Poly 3 :=
  ∑ r : Fin 3, (pderiv (false,r) (weights i k) * weights j r -
                weights i r * pderiv (false,r) (weights j k))

private theorem linear_bracket (i j : Fin 3) : bracket (linearMomentum i) (linearMomentum j) =
    ∑ k : Fin 3, commutatorCoeff i j k * momentum k := by
  simp only [bracket,momentum_deriv,position_deriv,commutatorCoeff,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem base_base (i j : Fin 3) : bracket (base i) (base j)=0 := by simp [bracket,base_free]

/-- The mixed generator brackets reduce to the adjugate identity. -/
private theorem inverse_pair (a i : Fin 3) :
    ∑ k, jac a k * weights i k = if a=i then -2 else 0 := by
  have h := congrFun (congrFun (mul_adjugate jac) a) i
  simpa [Matrix.mul_apply,weights,determinant,Matrix.one_apply,mul_ite] using h

theorem base_cleared (i j : Fin 3) :
    bracket (base i) (cleared j) = if i=j then -2 else 0 := by
  rw [cleared_eq]
  simpa [bracket,momentum_deriv,base_free,jac] using inverse_pair i j

private abbrev Der := Derivation ℂ (Poly 3) (Poly 3)

/-- Each cofactor row acts on the position variables as a derivation. -/
private def fieldRow (i : Fin 3) : Der := ∑ r : Fin 3, weights i r • pderiv (false,r)

private theorem field_apply (i : Fin 3) (f : Poly 3) :
    fieldRow i f = ∑ r, weights i r * pderiv (false,r) f := by
  simp [fieldRow,Fin.sum_univ_succ,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul]

private theorem field_position (i k : Fin 3) : fieldRow i (position k)=weights i k := by
  classical
  simp [field_apply,position,Pi.single_apply]

private theorem field_base (i a : Fin 3) : fieldRow i (base a)=if a=i then -2 else 0 := by
  simpa [field_apply,jac,mul_comm] using inverse_pair a i

private theorem bracketField_base (i j a : Fin 3) : ⁅fieldRow j,fieldRow i⁆ (base a)=0 := by
  rw [Derivation.commutator_apply,field_base,field_base]
  split_ifs <;> simp [pderiv_two,field_apply]

private theorem chain (D : Der) (f : Poly 3) :
    D f=∑ v : Var 3, D (X v) * pderiv v f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [pderiv_C]
  | add f g hf hg => simp [map_add,mul_add,Finset.sum_add_distrib,hf,hg]
  | mul_X f j h =>
    classical
    simp [Derivation.leibniz,smul_eq_mul,pderiv_mul,Pi.single_apply,h,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,mul_assoc,mul_left_comm,mul_comm,Finset.mul_sum]

/-- The commutator kills each base coordinate. The invertible Jacobian then
forces it to kill each position variable as well. -/
private theorem bracketField_position (i j k : Fin 3) : ⁅fieldRow j,fieldRow i⁆ (position k)=0 := by
  let D : Der := ⁅fieldRow j,fieldRow i⁆
  let v := fun k => D (position k)
  have hv : jac *ᵥ v=0 := by
    funext a
    have h := (chain D (base a)).symm.trans (bracketField_base i j a)
    simpa [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,base_free,v,position,
      jac,mul_comm] using h
  have adj := congrArg (fun u => (Matrix.adjugate jac) *ᵥ u) hv
  simp only [mulVec_mulVec,adjugate_mul,determinant,smul_mulVec_assoc,one_mulVec,mulVec_zero] at adj
  have hk := congrFun adj k
  change (-2 : Poly 3)*v k=0 at hk
  apply (mul_eq_zero.mp hk).resolve_left
  intro h
  have e := congrArg (aeval (fun _ : Var 3 => (0:ℂ))) h
  simp only [map_neg,map_ofNat,map_zero] at e
  norm_num at e

private theorem commutator_zero (i j k : Fin 3) : commutatorCoeff i j k=0 := by
  have h := bracketField_position i j k
  rw [Derivation.commutator_apply,field_position,field_position,field_apply,field_apply] at h
  simpa [commutatorCoeff,Finset.sum_sub_distrib,mul_comm] using h

theorem cleared_cleared (i j : Fin 3) : bracket (cleared i) (cleared j)=0 := by
  simp [cleared_eq,linear_bracket,commutator_zero]

end Autoproofs.Poisson
