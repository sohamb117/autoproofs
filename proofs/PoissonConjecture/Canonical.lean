import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

noncomputable section
namespace Autoproofs.Poisson
open MvPolynomial Finset

/-- False indexes positions and true indexes momenta. -/
abbrev Var (n : ℕ) := Bool × Fin n
abbrev Poly (n : ℕ) := MvPolynomial (Var n) ℂ
variable {n : ℕ}

def bracket (f g : Poly n) : Poly n :=
  ∑ i : Fin n, (pderiv (false,i) f * pderiv (true,i) g -
                pderiv (true,i) f * pderiv (false,i) g)

theorem bracket_swap (f g : Poly n) : bracket f g = -bracket g f := by
  unfold bracket
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem bracket_add_left (f g h : Poly n) : bracket (f+g) h = bracket f h + bracket g h := by
  unfold bracket
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [map_add]
  ring

theorem bracket_mul_left (f g h : Poly n) : bracket (f*g) h = f*bracket g h + g*bracket f h := by
  unfold bracket
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [pderiv_mul]
  ring

theorem bracket_const (a : ℂ) (g : Poly n) : bracket (C a) g=0 := by
  simp [bracket,pderiv_C]

theorem bracket_x_right (f : Poly n) (i : Fin n) :
    bracket f (X (false,i)) = -pderiv (true,i) f := by
  classical
  simp [bracket,pderiv_X,Pi.single_apply,Finset.sum_ite_eq',Finset.sum_neg_distrib]

theorem bracket_p_right (f : Poly n) (i : Fin n) :
    bracket f (X (true,i)) = pderiv (false,i) f := by
  classical
  simp [bracket,pderiv_X,Pi.single_apply,Finset.sum_ite_eq']

/-- A substitution preserves the bracket on all polynomials once it does so on generators. -/
theorem preserves_of_generators (v : Var n → Poly n)
    (hv : ∀ i j, bracket (v i) (v j) = aeval v (bracket (X i) (X j))) :
    ∀ f g : Poly n, bracket (aeval v f) (aeval v g) = aeval v (bracket f g) := by
  let P := fun f g : Poly n => bracket (aeval v f) (aeval v g) = aeval v (bracket f g)
  have flip {f g} (h : P f g) : P g f := by
    unfold P at *
    rw [bracket_swap (aeval v g),bracket_swap g,map_neg,h]
  have close (g : Poly n) (hg : ∀ i, P (X i) g) : ∀ f, P f g := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp [P,bracket_const]
    | add f h hf hh =>
      change bracket (aeval v (f+h)) _ = _
      rw [map_add,bracket_add_left,bracket_add_left,map_add,hf,hh]
    | mul_X f j hf =>
      change bracket (aeval v (f*X j)) _ = _
      rw [map_mul,bracket_mul_left,bracket_mul_left,map_add,map_mul,map_mul,hf,hg]
  intro f g
  exact close g (fun i => flip (close (X i) (fun j => by simpa [P] using hv j i) g)) f

def PoissonConjecture (n : ℕ) := ∀ φ : Poly n →ₐ[ℂ] Poly n,
  (∀ f g, bracket (φ f) (φ g) = φ (bracket f g)) → Function.Bijective φ

/-- A collision on affine points certifies failure of surjectivity on the polynomial algebra. -/
structure Witness (n : ℕ) where
  images : Var n → Poly n
  canonical : ∀ i j, bracket (images i) (images j) = aeval images (bracket (X i) (X j))
  leftPoint : Var n → ℂ
  rightPoint : Var n → ℂ
  distinct : leftPoint ≠ rightPoint
  collide : ∀ i, aeval leftPoint (images i) = aeval rightPoint (images i)

theorem Witness.not_surjective (w : Witness n) :
    ¬ Function.Surjective (aeval w.images : Poly n →ₐ[ℂ] Poly n) := by
  intro surj
  have eq : (aeval w.leftPoint).comp (aeval w.images) =
      (aeval w.rightPoint).comp (aeval w.images) := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa using w.collide i
  apply w.distinct
  funext i
  obtain ⟨g,hg⟩ := surj (X i)
  have h := DFunLike.congr_fun eq g
  change aeval w.leftPoint (aeval w.images g) = aeval w.rightPoint (aeval w.images g) at h
  simpa [hg] using h

theorem Witness.refutes (w : Witness n) : ¬ PoissonConjecture n :=
  fun pc => w.not_surjective (pc (aeval w.images) (preserves_of_generators _ w.canonical)).2

end Autoproofs.Poisson
