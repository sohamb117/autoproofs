import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Four quotient vectors that sum to zero and span three dimensions form a circuit.
Nonzero directions on the binary plane force a repeated direction in a basis. -/
namespace BinaryCrossingCircuit

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Deleting any one term from a zero-sum list preserves its linear span. -/
theorem delete_span {n : ℕ} (r : Fin (n + 1) → V) (hsum : ∑ i, r i = 0)
    (k : Fin (n + 1)) :
    Submodule.span K (Set.range fun s => r (k.succAbove s)) =
      Submodule.span K (Set.range r) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨s, rfl⟩
    exact Set.mem_range_self _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases h : i = k
    · subst i
      rw [Fin.sum_univ_succAbove r k] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum]
      apply Submodule.neg_mem
      exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, rfl⟩
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq h
      exact Submodule.subset_span ⟨s, rfl⟩

/-- Every deletion gives a basis for the span when the sum vanishes and
the span has codimension one in the coefficient space. -/
theorem delete_independent {n : ℕ} (r : Fin (n + 1) → V) (hsum : ∑ i, r i = 0)
    (hdim : Module.finrank K (Submodule.span K (Set.range r)) = n)
    (k : Fin (n + 1)) : LinearIndependent K fun s => r (k.succAbove s) := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Fin n) = Module.finrank K (Submodule.span K _)
  rw [Fintype.card_fin, delete_span r hsum k, hdim]

/-- A zero-sum packet admits a bilinear refactor using the surviving pair
vectors and coefficient differences. This directly applies to tensor products. -/
theorem refactor {n : ℕ} {W X : Type*} [AddCommGroup W] [Module K W]
    [AddCommGroup X] [Module K X] (B : V →ₗ[K] W →ₗ[K] X)
    (r : Fin (n + 1) → V) (x : Fin (n + 1) → W)
    (hsum : ∑ i, r i = 0) (k : Fin (n + 1)) :
    ∑ i, B (r i) (x i) =
      ∑ j, B (r (k.succAbove j)) (x (k.succAbove j) - x k) := by
  have vanish : ∑ i, B (r i) (x k) = 0 := by
    change ∑ i, B.flip (x k) (r i) = 0
    rw [← map_sum, hsum, map_zero]
  calc
    _ = ∑ i, B (r i) (x i - x k) := by simp [map_sub, Finset.sum_sub_distrib, vanish]
    _ = _ := by rw [Fin.sum_univ_succAbove _ k]; simp

private theorem off_pair (i j : Fin 4) : ∃ k, i ≠ k ∧ j ≠ k := by
  revert i j
  decide +kernel

/-- In a four-element circuit all four vectors are distinct. -/
theorem vectors_injective (r : Fin 4 → V) (hsum : ∑ i, r i = 0)
    (hdim : Module.finrank K (Submodule.span K (Set.range r)) = 3) :
    Function.Injective r := by
  intro i j h
  obtain ⟨k, hi, hj⟩ := off_pair i j
  obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hj
  exact congrArg k.succAbove ((delete_independent r hsum hdim k).injective h)

/-- Four marked, nonzero binary plane directions have two equal entries. -/
theorem repeated_direction (u : Fin 4 → Fin 2 → ZMod 2) (hu : ∀ i, u i ≠ 0) :
    ∃ i j, i ≠ j ∧ u i = u j := by
  revert u
  decide +kernel

/-- Among four zero-sum vectors spanning dimension three there is a basis
containing two vectors with identical nonzero binary plane direction. -/
theorem basis_with_repeated_direction (r : Fin 4 → V) (hsum : ∑ i, r i = 0)
    (hdim : Module.finrank K (Submodule.span K (Set.range r)) = 3)
    (u : Fin 4 → Fin 2 → ZMod 2) (hu : ∀ i, u i ≠ 0) :
    ∃ (k : Fin 4) (s t : Fin 3), s ≠ t ∧
      u (k.succAbove s) = u (k.succAbove t) ∧
      LinearIndependent K (fun j => r (k.succAbove j)) ∧
      Submodule.span K (Set.range fun j => r (k.succAbove j)) =
        Submodule.span K (Set.range r) := by
  obtain ⟨i, j, hij, h⟩ := repeated_direction u hu
  obtain ⟨k, hi, hj⟩ := off_pair i j
  obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hj
  exact ⟨k, s, t, fun e => hij (congrArg k.succAbove e), h,
    delete_independent r hsum hdim k, delete_span r hsum k⟩

#print axioms delete_span
#print axioms delete_independent
#print axioms refactor
#print axioms vectors_injective
#print axioms repeated_direction
#print axioms basis_with_repeated_direction

end BinaryCrossingCircuit
