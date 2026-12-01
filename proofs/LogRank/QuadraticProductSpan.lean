import proofs.LogRank.QuadraticCoefficientSpace

/-! The observed pair products of a sign basis generate a subspace
determined by the linear span of the sign vectors. -/

namespace LogRank.QuadraticProductSpan

open Submodule

variable {I J X : Type*}

def productSpace (C : I → X → ℝ) : Submodule ℝ (X → ℝ) :=
  span ℝ (insert (1 : X → ℝ) {w | ∃ i j, i ≠ j ∧ w = C i * C j})

def squareSpace (W : Submodule ℝ (X → ℝ)) : Submodule ℝ (X → ℝ) :=
  span ℝ (insert (1 : X → ℝ) {w | ∃ u ∈ W, ∃ v ∈ W, w = u*v})

theorem intrinsic (C : I → X → ℝ) (signs : ∀ i x, (C i x)^2 = 1) :
    productSpace C = squareSpace (span ℝ (Set.range C)) := by
  let W := span ℝ (Set.range C)
  have base (i : I) : C i ∈ W := subset_span ⟨i,rfl⟩
  have one : (1 : X → ℝ) ∈ productSpace C := subset_span (Set.mem_insert _ _)
  have pair (i j : I) : C i*C j ∈ productSpace C := by
    by_cases eqn : i=j
    · subst j
      have eq_one : C i*C i = 1 := funext fun x ↦ (pow_two (C i x)).symm.trans (signs i x)
      exact eq_one ▸ one
    · exact subset_span (Set.mem_insert_of_mem _ ⟨i,j,eqn,rfl⟩)
  apply le_antisymm
  · apply span_le.mpr
    rintro w (rfl|⟨i,j,_,rfl⟩)
    · exact subset_span (Set.mem_insert _ _)
    · exact subset_span (Set.mem_insert_of_mem _ ⟨C i,base i,C j,base j,rfl⟩)
  · apply span_le.mpr
    rintro w (rfl|⟨u,hu,v,hv,rfl⟩)
    · exact one
    · have generate (a : X → ℝ) (on_generators : ∀ i : I, a*C i ∈ productSpace C) :
          ∀ v ∈ W, a*v ∈ productSpace C := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem z hz => rcases hz with ⟨i,rfl⟩; exact on_generators i
        | zero => simpa using (productSpace C).zero_mem
        | add x y hx hy ix iy => simpa [mul_add] using (productSpace C).add_mem ix iy
        | smul a' y hy iy => simpa only [mul_smul_comm] using (productSpace C).smul_mem a' iy
      apply generate u _ v hv
      intro i
      rw [mul_comm]
      exact generate (C i) (pair i) u hu

theorem invariant (C : I → X → ℝ) (D : J → X → ℝ)
    (signsC : ∀ i x, (C i x)^2=1) (signsD : ∀ j x, (D j x)^2=1)
    (same : span ℝ (Set.range C) = span ℝ (Set.range D)) : productSpace C = productSpace D := by
  rw [intrinsic C signsC, intrinsic D signsD, same]

end LogRank.QuadraticProductSpan
