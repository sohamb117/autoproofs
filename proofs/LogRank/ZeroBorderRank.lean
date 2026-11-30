import Mathlib.Data.Matrix.Rank

/-! A zero row and zero column force the all-ones complement to gain exactly
one rank in any field. -/

namespace LogRank.ZeroBorderRank

def complement {X Y K : Type*} [One K] [Sub K] (M : Matrix X Y K) : Matrix X Y K :=
  fun x y ↦ 1 - M x y

theorem complement_rank {X Y K : Type*} [Fintype X] [Fintype Y] [Field K]
    (M : Matrix X Y K) (x₀ : X) (y₀ : Y)
    (hr : ∀ y, M x₀ y = 0) (hc : ∀ x, M x y₀ = 0) :
    (complement M).rank = M.rank + 1 := by
  let v : Y → K := fun _ ↦ 1
  let U := Submodule.span K (Set.range M.row)
  let V := Submodule.span K ({v} : Set (Y → K))
  let S := Submodule.span K (Set.range (complement M).row)
  have cv (x : X) : (complement M).row x = v - M.row x := rfl
  have hvS : v ∈ S := by
    apply Submodule.subset_span
    refine ⟨x₀,?_⟩
    funext y
    simp [Matrix.row_apply, complement, hr, v]
  have hvV : v ∈ V := Submodule.subset_span (Set.mem_singleton _)
  have spans : S = U ⊔ V := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      rw [cv]
      apply (U ⊔ V).sub_mem
      · exact (show V ≤ U ⊔ V from le_sup_right) hvV
      · exact (show U ≤ U ⊔ V from le_sup_left) (Submodule.subset_span ⟨x,rfl⟩)
    · apply sup_le
      · apply Submodule.span_le.mpr
        rintro _ ⟨x,rfl⟩
        have h : (complement M).row x ∈ S := Submodule.subset_span ⟨x,rfl⟩
        simpa [cv] using S.sub_mem hvS h
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvS)
  have vanish : U ≤ LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Y ↦ K) y₀) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact hc x
  have independent : Disjoint U V := by
    apply Submodule.disjoint_span_singleton_of_not_mem
    intro h
    exact one_ne_zero (show v y₀ = 0 from vanish h)
  have vn : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h y₀)
  have dims := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [independent.eq_bot, finrank_bot, add_zero, show Module.finrank K V = 1 from
    finrank_span_singleton vn] at dims
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  change Module.finrank K S = Module.finrank K U + 1
  rwa [spans]

end LogRank.ZeroBorderRank
