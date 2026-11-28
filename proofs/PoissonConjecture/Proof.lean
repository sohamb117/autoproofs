import proofs.PoissonConjecture.Brackets
import proofs.PoissonConjecture.Fiber
import proofs.PoissonConjecture.Extension

noncomputable section
namespace Autoproofs.Poisson
open MvPolynomial Matrix

/-- Embed a configuration-space point in the zero section of its cotangent bundle. -/
def zeroSection (x y z : ℂ) (i : Var 3) : ℂ := if i.1 then 0 else ![x,y,z] i.2

theorem eval_zeroSection (x y z : ℂ) (i : Var 3) :
    aeval (zeroSection x y z) (images i) =
      zeroSection (first x y z) (second x y z) (third x y z) i := by
  rcases i with ⟨b,i⟩
  cases b <;> fin_cases i <;>
    simp [images,base,lifted,cleared,cofactorMomentum,position,momentum,zeroSection,first,second,third]

theorem three_lifted_preimages (i : Var 3) :
    aeval (zeroSection 0 0 (-1/4)) (images i) = zeroSection (-1/4) 0 0 i ∧
    aeval (zeroSection 1 (-3/2) (13/2)) (images i) = zeroSection (-1/4) 0 0 i ∧
    aeval (zeroSection (-1) (3/2) (13/2)) (images i) = zeroSection (-1/4) 0 0 i := by
  norm_num [eval_zeroSection,first,second,third]

def dimensionThree : Witness 3 where
  images := images
  canonical := canonical_images
  leftPoint := zeroSection 0 0 (-1/4)
  rightPoint := zeroSection 1 (-3/2) (13/2)
  distinct := by
    intro h
    have eq := congrFun h (false,0)
    norm_num [zeroSection] at eq
  collide := fun i => (three_lifted_preimages i).1.trans (three_lifted_preimages i).2.1.symm

def witness : (k : ℕ) → Witness (3+k)
  | 0 => dimensionThree
  | k+1 => (witness k).extend

/-- In every stated dimension, the substitution preserves the actual bracket for
every pair of complex polynomials and is not surjective as a complex-algebra map. -/
theorem counterexample (n : ℕ) (hn : 3≤n) :
    ∃ φ : Poly n →ₐ[ℂ] Poly n,
      (∀ f g, bracket (φ f) (φ g) = φ (bracket f g)) ∧ ¬ Function.Surjective φ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  let w := witness k
  exact ⟨aeval w.images,preserves_of_generators _ w.canonical,w.not_surjective⟩

theorem poisson_conjecture_false (n : ℕ) (hn : 3≤n) : ¬ PoissonConjecture n := by
  obtain ⟨φ,hφ,hs⟩ := counterexample n hn
  exact fun pc => hs (pc φ hφ).2

end Autoproofs.Poisson
