import proofs.MatrixMultiplicationRank.DirectSumSubstitution
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Matrix.Block

namespace ThreeDimensionalQuotient
open Matrix Module Submodule

variable {F T I : Type} [Field F] [Fintype T] [Fintype I] [DecidableEq I]

/-- After restricting a two-row Jordan block to a graph, its two surviving sets
of outputs give identity diagonal blocks and a zero lower-left block. -/
theorem triangular_cost {K : Type} [Fintype K]
    (L : Matrix (I ⊕ I) K F) (R : Matrix K (I ⊕ I) F) (X : Matrix I I F)
    (h : L*R = fromBlocks 1 X 0 1) : 2*Fintype.card I ≤ Fintype.card K := by
  classical
  let N := fromBlocks (1 : Matrix I I F) (-X) (0 : Matrix I I F) (1 : Matrix I I F)
  have inv : L * (R * N) = 1 := by
    rw [← Matrix.mul_assoc,h]
    simp [N,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
  have bound := (Matrix.rank_mul_le_left L (R*N)).trans (Matrix.rank_le_card_width L)
  simpa [inv, two_mul] using bound

/-- Exact two-row Jordan computation on m columns needs at least 3m terms.
Rows x and y are the second input coefficients on the two independent row
variables. Seven coefficient blocks suffice for the substitution and the
triangular rank calculation. -/
theorem jordan_lower
    (a b : T → F) (f g x y : T → I → F)
    (recover : ∀ i, ∑ t, (b t * f t i) • x t = (1 : Matrix I I F) i)
    (zeroA : ∀ i, ∑ t, (a t * f t i) • x t = 0)
    (zeroB : ∀ i, ∑ t, (a t * g t i) • x t = 0)
    (zeroC : ∀ i, ∑ t, (b t * g t i) • x t = 0)
    (valueA : ∀ i, ∑ t, (a t * f t i) • y t = (1 : Matrix I I F) i)
    (valueB : ∀ i, ∑ t, (a t * g t i) • y t = 0)
    (valueC : ∀ i, ∑ t, (b t * g t i) • y t = (1 : Matrix I I F) i) :
    3*Fintype.card I ≤ Fintype.card T := by
  classical
  have spanning : span F (Set.range x) = ⊤ := by
    apply top_unique
    intro u _
    have row (i : I) : (1 : Matrix I I F) i ∈ span F (Set.range x) := by
      rw [← recover i]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (subset_span ⟨t,rfl⟩)
    have expand : ∑ i, u i • (1 : Matrix I I F) i = u := by
      ext j
      simp [Finset.sum_apply,Matrix.one_apply, mul_ite, Finset.sum_ite_eq']
    rw [← expand]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row i)
  let weight (t : T) (j : Fin 3) (i : I) : F :=
    if j=0 then a t * f t i else if j=1 then a t * g t i else b t * g t i
  let target (j : Fin 3) (i : I) : I → F := if j=1 then 0 else (1 : Matrix I I F) i
  have van : ∀ j i, ∑ t, weight t j i • x t = 0 := by
    intro j i
    fin_cases j <;> simp [weight,zeroA,zeroB,zeroC]
  have val : ∀ j i, ∑ t, weight t j i • y t = target j i := by
    intro j i
    fin_cases j <;> simp [weight,target,valueA,valueB,valueC]
  obtain ⟨s,v,count,values⟩ :=
    DirectSumSubstitution.remove_spanning_axis x y weight target spanning van val
  let L : Matrix (I⊕I) s F := fun i t => Sum.elim (f t.1) (g t.1) i
  let R : Matrix s (I⊕I) F := fun t j => Sum.elim (fun k => a t.1 * v t.1 k)
    (fun k => b t.1 * v t.1 k) j
  let M := L * R
  have blocks : L*R = fromBlocks 1 (fun i j => M (.inl i) (.inr j)) 0 1 := by
    ext (i|i) (j|j)
    · have z := congrFun (values 0 i) j
      change (∑ t : s, f t.1 i * (a t.1 * v t.1 j)) = (1 : Matrix I I F) i j
      rw [Finset.sum_coe_sort s (fun t : T => f t i * (a t * v t j))]
      simpa [weight,target,Finset.sum_apply,mul_assoc,mul_left_comm,mul_comm] using z
    · rfl
    · have z := congrFun (values 1 i) j
      change (∑ t : s, g t.1 i * (a t.1 * v t.1 j)) = 0
      rw [Finset.sum_coe_sort s (fun t : T => g t i * (a t * v t j))]
      simpa [weight,target,Finset.sum_apply,mul_assoc,mul_left_comm,mul_comm] using z
    · have z := congrFun (values 2 i) j
      change (∑ t : s, g t.1 i * (b t.1 * v t.1 j)) = (1 : Matrix I I F) i j
      rw [Finset.sum_coe_sort s (fun t : T => g t i * (b t * v t j))]
      simpa [weight,target,Finset.sum_apply,mul_assoc,mul_left_comm,mul_comm] using z
  have rem := triangular_cost L R _ blocks
  simp only [Module.finrank_pi, Fintype.card_coe] at count rem
  omega

/-- In a ten-term restriction with full nine-dimensional middle output, the
paired endpoint factors modulo the target span have rank at most one. -/
theorem residual_rank_at_most_one {J K : Type} [Fintype J] [Fintype K]
    (P : Matrix J T F) (B : Matrix T K F) (cancel : P * B = 0)
    (outputRank : 9 ≤ B.rank) (lengthBound : Fintype.card T ≤ 10) : P.rank ≤ 1 := by
  have budget := Matrix.rank_add_rank_le_card_of_mul_eq_zero cancel
  omega

#print axioms residual_rank_at_most_one
#print axioms triangular_cost
#print axioms jordan_lower
end ThreeDimensionalQuotient
