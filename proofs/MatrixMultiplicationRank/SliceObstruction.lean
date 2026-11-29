import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis

namespace SliceObstruction
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
abbrev V (K : Type*) := Fin 5 → K

/-- A concise five-dimensional slice space cannot have a five-term decomposition
if all of its pure matrices lie in a proper hyperplane. A and B are the two linear
maps supplied by a five-term decomposition. B sends the five basis vectors to
the five pure matrices. -/
theorem factors_impossible (G : V K →ₗ[K] W) (inj : Function.Injective G)
    (pure : W → Prop) (L : V K →ₗ[K] K) (hne : L ≠ 0)
    (h : ∀ x, pure (G x) → L x = 0)
    (A : V K →ₗ[K] V K) (B : V K →ₗ[K] W) (factor : G = B.comp A)
    (hB : ∀ i, pure (B ((Pi.basisFun K (Fin 5)) i))) : False := by
  have hi : Function.Injective A := by
    intro x y eq
    apply inj
    simp only [factor, LinearMap.comp_apply, eq]
  let U := LinearEquiv.ofBijective A ⟨hi, LinearMap.surjective_of_injective hi⟩
  have hz : L.comp U.symm.toLinearMap = 0 := by
    apply (Pi.basisFun K (Fin 5)).ext
    intro i
    change L (U.symm ((Pi.basisFun K (Fin 5)) i)) = 0
    apply h
    rw [factor, LinearMap.comp_apply]
    change pure (B (U (U.symm ((Pi.basisFun K (Fin 5)) i))))
    rw [U.apply_symm_apply]
    exact hB i
  apply hne
  apply LinearMap.ext
  intro x
  have z := LinearMap.congr_fun hz (U x)
  simpa using z

/-- All 2-by-2 minors of an outer product vanish. -/
theorem pure_minor (a b c d : K) : (a*c)*(b*d)-(a*d)*(b*c)=0 := by ring

theorem square_witness (l : K) (minors coeff : Fin 15 → K)
    (sum_cert : l^2 = ∑ i, coeff i * minors i) (hz : ∀ i, minors i=0) : l=0 := by
  have z : l^2=0 := by simpa [hz] using sum_cert
  exact pow_eq_zero z

#print axioms factors_impossible
#print axioms pure_minor
#print axioms square_witness
end SliceObstruction
