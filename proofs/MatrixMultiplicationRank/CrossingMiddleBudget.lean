import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! At a physical cut, the crossing endpoint pairs give a map from the
crossing coefficient space to a space of matrices. Middle functionals
vanishing on the local tensor map into its kernel. -/
namespace CrossingMiddleBudget

open Module LinearMap

variable {K U E V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup E] [Module K E] [AddCommGroup V] [Module K V]
  [FiniteDimensional K U] [FiniteDimensional K E]

/-- Here U is spanned by the local middle space P and the crossing middle
factors. Evaluation on the latter is consequently injective on the dual of
U/P. The endpoint-pair map f kills these evaluations by the off-diagonal
equation. Its rank is at least the off-diagonal tensor rank k. -/
theorem joined_middle_budget (P : Submodule K U) (f : E →ₗ[K] V)
    (evaluation : Dual K (U ⧸ P) →ₗ[K] E) (injective : Function.Injective evaluation)
    (off : f.comp evaluation = 0) (k : ℕ) (pairRank : k ≤ finrank K (range f)) :
    finrank K U + k ≤ finrank K P + finrank K E := by
  have hker : range evaluation ≤ ker f := LinearMap.range_le_ker_iff.mpr off
  have hdim := Submodule.finrank_mono hker
  have de := (LinearEquiv.ofInjective evaluation injective).finrank_eq
  rw [Subspace.dual_finrank_eq] at de
  have re := f.finrank_range_add_finrank_ker
  have qu := P.finrank_quotient_add_finrank
  omega

#print axioms joined_middle_budget

end CrossingMiddleBudget
