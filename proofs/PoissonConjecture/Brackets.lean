import proofs.PoissonConjecture.Cofactors

noncomputable section
namespace Autoproofs.Poisson
open MvPolynomial

private theorem scalar_left (c : ℂ) (f g : Poly 3) :
    bracket (C c*f) g = C c * bracket f g := by rw [bracket_mul_left,bracket_const,mul_zero,add_zero]

private theorem scalar_right (c : ℂ) (f g : Poly 3) :
    bracket f (C c*g) = C c * bracket f g := by
  rw [bracket_swap f,scalar_left,bracket_swap g]; ring

private theorem base_lifted (i j : Fin 3) : bracket (base i) (lifted j) = if i=j then 1 else 0 := by
  rw [lifted,scalar_right,base_cleared]
  by_cases h : i=j
  · simp only [if_pos h]
    have eq : (-1/2 : ℂ)*(-2)=1 := by norm_num
    simpa only [map_mul,map_neg,map_ofNat,map_one] using congrArg (C : ℂ → Poly 3) eq
  · simp [h]

def images (v : Var 3) := if v.1 then lifted v.2 else base v.2

theorem canonical_images (i j : Var 3) : bracket (images i) (images j) =
    aeval images (bracket (X i) (X j)) := by
  rcases i with ⟨a,i⟩
  rcases j with ⟨b,j⟩
  cases a <;> cases b
  · simp [images,base_base,bracket_x_right,pderiv_X,Pi.single_apply]
  · by_cases i=j <;> simp_all [images,base_lifted,bracket_p_right,pderiv_X,Pi.single_apply]
  · rw [bracket_swap (images (true,i))]
    by_cases h : i=j <;> simp_all [images,base_lifted,bracket_x_right,pderiv_X,Pi.single_apply,eq_comm]
  · simp [images,lifted,scalar_left,scalar_right,cleared_cleared,bracket_p_right,pderiv_X,Pi.single_apply]

end Autoproofs.Poisson
