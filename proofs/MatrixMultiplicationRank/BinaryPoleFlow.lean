import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace MatrixRank.BinaryPoleFlow

section Flags
variable {K X Y : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- Taking spans turns a potential on nonzero vectors into compatible linear filtrations. -/
theorem span_potential (A : X →ₗ[K] Y) (p : X → ℤ) (q : Y → ℤ) (s k : ℤ)
    (h : ∀ v, A v ≠ 0 → p v + 1 - s ≤ q (A v)) :
    (Submodule.span K {v : X | k ≤ p v}).map A ≤
      Submodule.span K {v : Y | k + 1 - s ≤ q v} := by
  rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
  intro v hv
  change A v ∈ Submodule.span K {y : Y | k + 1 - s ≤ q y}
  by_cases hz : A v = 0
  · rw [hz]
    exact (Submodule.span K _).zero_mem
  · apply Submodule.subset_span
    have hv' : k ≤ p v := hv
    have hq := h v hz
    change k + 1 - s ≤ q (A v)
    omega

end Flags

section Flow
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

/-- The total change of a potential vanishes on a circulation. -/
theorem potential_sum (src dst : E → V) (m : E → ℤ) (p : V → ℤ)
    (conserve : ∀ v, ∑ e, (if dst e = v then m e else 0) =
      ∑ e, (if src e = v then m e else 0)) :
    ∑ e, m e * p (dst e) = ∑ e, m e * p (src e) := by
  have expand (f : E → V) : ∑ e, m e * p (f e) =
      ∑ v, (∑ e, if f e = v then m e else 0) * p v := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [ite_mul]
  rw [expand dst, expand src]
  simp_rw [conserve]

end Flow

#print axioms span_potential
#print axioms potential_sum
end MatrixRank.BinaryPoleFlow
