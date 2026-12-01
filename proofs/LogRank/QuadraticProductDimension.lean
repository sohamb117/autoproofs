import proofs.LogRank.QuadraticCoefficientSpace
import proofs.LogRank.QuadraticPairIndices
import proofs.LogRank.QuadraticProductSpan

/-! Rank-nullity for the observed vectors of pointwise products. Adding a
constant coefficient accommodates off-diagonal quadratic evaluations that
are constant on the row set. -/

namespace LogRank.QuadraticProductDimension

open Finset Matrix Submodule QuadraticCoefficientSpace QuadraticPairIndices

noncomputable section

variable {I X : Type*} [Fintype I] [LinearOrder I]

abbrev productSpace (C : I → X → ℝ) := QuadraticProductSpan.productSpace C

private def observe (C : I → X → ℝ) : (ℝ × coeffSpace I) →ₗ[ℝ] (X → ℝ) where
  toFun q := q.1 • (1 : X → ℝ) + quadratic C q.2.val
  map_add' p q := by ext x; simp [add_smul]; ring
  map_smul' a q := by ext x; simp [smul_add, smul_smul, mul_add]

omit [LinearOrder I] in
private theorem eval_zero (C : I → X → ℝ) (p : LinearMap.ker (observe C)) (x : X) :
    p.val.1 + quadratic C p.val.2.val x = 0 := by
  have eqn := congrFun (LinearMap.mem_ker.mp p.property) x
  change p.val.1 * 1 + quadratic C p.val.2.val x = 0 at eqn
  simpa only [mul_one] using eqn

/-- Forgetting the constant coefficient identifies the kernel precisely
with the symmetric off-diagonal evaluations that are constant. -/
private def kernelEquiv (C : I → X → ℝ) (x₀ : X) : LinearMap.ker (observe C) ≃ₗ[ℝ] relations C where
  toFun p := ⟨p.val.2.val, p.val.2.property.1, p.val.2.property.2, fun x y ↦ by
    have hx := eval_zero C p x
    have hy := eval_zero C p y
    linarith⟩
  invFun z := ⟨(-quadratic C z.val x₀, ⟨z.val,z.property.1,z.property.2.1⟩), by
    apply LinearMap.mem_ker.mpr
    funext x
    change -quadratic C z.val x₀ * 1 + quadratic C z.val x = 0
    rw [z.property.2.2 x x₀, mul_one, neg_add_cancel]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change -quadratic C p.val.2.val x₀ = p.val.1
      linarith [eval_zero C p x₀]
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def spot (i j : I) : Matrix I I ℝ :=
  fun a b ↦ if a = i then (if b = j then 1 else 0) else 0

omit [Fintype I] in
private theorem spot_flip (i j a b : I) : spot i j a b = spot j i b a := by
  by_cases h : a=i <;> by_cases g : b=j <;> simp [spot,h,g]

private def twin (i j : I) (ne : i ≠ j) : coeffSpace I :=
  ⟨spot i j + spot j i, fun a ↦ by
    by_cases h : a=i <;> by_cases g : a=j <;> simp_all [spot],
    fun a b ↦ by
      change spot i j a b + spot j i a b = spot i j b a + spot j i b a
      rw [spot_flip i j a b, spot_flip j i a b, add_comm]⟩

private theorem eval_spot (C : I → X → ℝ) (i j : I) : quadratic C (spot i j) = C i * C j := by
  funext x
  simp [quadratic, spot, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_irrel]

private theorem range_observe (C : I → X → ℝ) : LinearMap.range (observe C) = productSpace C := by
  apply le_antisymm
  · rintro _ ⟨⟨a,z⟩,rfl⟩
    apply Submodule.add_mem
    · exact (productSpace C).smul_mem a (subset_span (Set.mem_insert _ _))
    · have expand : quadratic C z.val = ∑ i,∑ j, (z.val i j) • (C i * C j) := by
        ext x
        simp [quadratic, Finset.sum_apply]
      rw [expand]
      apply sum_mem
      intro i _
      apply sum_mem
      intro j _
      by_cases h : i = j
      · subst j
        rw [z.property.1 i, zero_smul]
        exact zero_mem _
      · exact (productSpace C).smul_mem _ (subset_span (Set.mem_insert_of_mem _ ⟨i,j,h,rfl⟩))
  · apply span_le.mpr
    intro w hw
    rcases hw with rfl | ⟨i,j,ne,rfl⟩
    · exact ⟨(1,0),by simp [observe]⟩
    · refine ⟨(0, (1/2 : ℝ) • twin i j ne), ?_⟩
      change (0 : ℝ) • (1 : X → ℝ) + quadratic C ((1/2 : ℝ) • (spot i j + spot j i)) = C i * C j
      rw [zero_smul, zero_add, map_smul, map_add, eval_spot, eval_spot]
      ext x
      simp
      ring

/-- The dimension of the quadratic relation space is the deficit in the
span of the observed constant and pair products. No independence or sign
condition on the original vectors is needed for this identity. -/
theorem dimension_add [Nonempty X] (C : I → X → ℝ) :
    Module.finrank ℝ (relations C) + Module.finrank ℝ (productSpace C) =
      1 + (Fintype.card I).choose 2 := by
  let x₀ := Classical.choice ‹Nonempty X›
  have dims := (observe C).finrank_range_add_finrank_ker
  rw [range_observe, (kernelEquiv C x₀).finrank_eq, Module.finrank_prod, Module.finrank_self] at dims
  rw [add_comm]
  exact dims.trans (congrArg (1 + ·) (finrank_forms I))

theorem dimension [Nonempty X] (C : I → X → ℝ) :
    Module.finrank ℝ (relations C) = 1 + (Fintype.card I).choose 2 -
      Module.finrank ℝ (productSpace C) := by
  have eqn := dimension_add C
  omega

/-- The observed product table has a constant column and one column for
each unordered pair of original indices. -/
def table (C : I → X → ℝ) : Matrix X (Option (Pair I)) ℝ :=
  fun x p ↦ match p with
    | none => 1
    | some q => C q.val.1 x * C q.val.2 x

theorem table_rank [Fintype X] (C : I → X → ℝ) :
    (table C).rank = Module.finrank ℝ (productSpace C) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have generators : Set.range (table C).col =
      insert (1 : X → ℝ) {w | ∃ i j, i ≠ j ∧ w = C i*C j} := by
    ext w
    constructor
    · rintro ⟨p,rfl⟩
      cases p with
      | none => exact Set.mem_insert _ _
      | some q => exact Set.mem_insert_of_mem _ ⟨_,_,q.property.ne,rfl⟩
    · rintro (rfl|⟨i,j,ne,rfl⟩)
      · exact ⟨none,rfl⟩
      · rcases lt_or_gt_of_ne ne with lt|gt
        · exact ⟨some ⟨(i,j),lt⟩,rfl⟩
        · exact ⟨some ⟨(j,i),gt⟩,mul_comm (C j) (C i)⟩
  rw [generators]
  rfl

/-- The rank of the observed product table depends only on the span
of the sign vectors, even for redundant generating families. -/
theorem table_rank_invariant {J : Type*} [Fintype J] [LinearOrder J] [Fintype X]
    (C : I → X → ℝ) (D : J → X → ℝ) (signsC : ∀ i x, (C i x)^2=1)
    (signsD : ∀ j x, (D j x)^2=1) (same : span ℝ (Set.range C) = span ℝ (Set.range D)) :
    (table C).rank = (table D).rank := by
  rw [table_rank, table_rank, show productSpace C = productSpace D from
    QuadraticProductSpan.invariant C D signsC signsD same]

/-- The relation dimension can be read from a single matrix rank. -/
theorem table_deficit [Fintype X] [Nonempty X] (C : I → X → ℝ) :
    Module.finrank ℝ (relations C) = 1 + (Fintype.card I).choose 2 - (table C).rank := by
  rw [table_rank]
  exact dimension C

end
end LogRank.QuadraticProductDimension
