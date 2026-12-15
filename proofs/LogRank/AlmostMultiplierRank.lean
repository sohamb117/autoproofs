import proofs.LogRank.FullMultiplierRank

/-! A row-dependent multiplier can fail to preserve its partner columns.
The rank of the error matrix bounds the overlap of the two row spans. -/

namespace LogRank.AlmostMultiplierRank

open Matrix Submodule

variable {X Y U V K : Type*} [Field K]

/-- The error made by using column e(y) for the row-dependent multiple of
column y. -/
def defect (M : Matrix X Y K) (tag : X → Bool) (b : Bool → K) (e : Y → Y) : Matrix X Y K :=
  fun x y ↦ M x (e y) - b (tag x) * M x y

/-- A linear operator on row vectors allows each partner to be a fixed
linear combination of columns. -/
def actionDefect (M : Matrix X Y K) (tag : X → Bool) (b : Bool → K)
    (T : (Y → K) →ₗ[K] (Y → K)) : Matrix X Y K :=
  fun x ↦ T (M.row x) - b (tag x) • M.row x

private abbrev rowSpace (M : Matrix X Y K) (f : U → X) :=
  span K (Set.range (fun u ↦ M.row (f u)))

private theorem rowSpace_le (M : Matrix X Y K) (f : U → X) :
    rowSpace M f ≤ span K (Set.range M.row) :=
  span_mono (by rintro _ ⟨u,rfl⟩; exact ⟨f u,rfl⟩)

private theorem shift_mem (M : Matrix X Y K) (tag : X → Bool) (b : Bool → K)
    (T : (Y → K) →ₗ[K] (Y → K)) (s : Bool) (f : U → X) (constant : ∀ u, tag (f u) = s) :
    rowSpace M f ≤ (span K (Set.range (actionDefect M tag b T).row)).comap
      (T - (b s) • LinearMap.id) := by
  apply span_le.mpr
  rintro _ ⟨u,rfl⟩
  change T (M.row (f u)) - b s • M.row (f u) ∈ span K (Set.range (actionDefect M tag b T).row)
  rw [← constant u]
  exact subset_span ⟨f u,rfl⟩

/-- Every vector common to the two row spans lies in the span of the
error rows. Subtracting its two shifted images cancels T and recovers
the vector up to a nonzero scalar. -/
theorem overlap_le (M : Matrix X Y K) (tag : X → Bool) (b : Bool → K)
    (T : (Y → K) →ₗ[K] (Y → K)) (different : b false ≠ b true)
    (f : U → X) (h : V → X) (hf : ∀ u, tag (f u) = false) (hh : ∀ v, tag (h v) = true) :
    span K (Set.range (M.submatrix f id).row) ⊓ span K (Set.range (M.submatrix h id).row)
      ≤ span K (Set.range (actionDefect M tag b T).row) := by
  let S := span K (Set.range (actionDefect M tag b T).row)
  intro w hw
  have left : T w - b false • w ∈ S := shift_mem M tag b T false f hf hw.1
  have right : T w - b true • w ∈ S := shift_mem M tag b T true h hh hw.2
  apply (S.smul_mem_iff (sub_ne_zero.mpr different)).mp
  have cancel : (T w - b true • w) - (T w - b false • w) = b false • w - b true • w := by abel
  rw [sub_smul, ← cancel]
  exact S.sub_mem right left

variable [Fintype X] [Fintype Y] [Fintype U] [Fintype V]

/-- The row classes have combined rank at most the parent rank plus the
rank of the error from the chosen linear partner operation. -/
theorem action_rank_sum_le (M : Matrix X Y K) (tag : X → Bool) (b : Bool → K)
    (T : (Y → K) →ₗ[K] (Y → K)) (different : b false ≠ b true)
    (f : U → X) (h : V → X) (hf : ∀ u, tag (f u) = false) (hh : ∀ v, tag (h v) = true) :
    (M.submatrix f id).rank + (M.submatrix h id).rank ≤ M.rank + (actionDefect M tag b T).rank := by
  let A := rowSpace M f
  let B := rowSpace M h
  have joined := Submodule.finrank_mono (sup_le (rowSpace_le M f) (rowSpace_le M h))
  have shared := Submodule.finrank_mono (overlap_le M tag b T different f h hf hh)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row,
    Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  exact dim.symm.le.trans (Nat.add_le_add joined shared)

/-- With a literal partner column e(y) for each y, the same bound only
requires the rank of the entrywise discrepancy. -/
theorem rank_sum_le (M : Matrix X Y K) (tag : X → Bool) (b : Bool → K) (e : Y → Y)
    (different : b false ≠ b true) (f : U → X) (h : V → X)
    (hf : ∀ u, tag (f u) = false) (hh : ∀ v, tag (h v) = true) :
    (M.submatrix f id).rank + (M.submatrix h id).rank ≤ M.rank + (defect M tag b e).rank := by
  let T : (Y → K) →ₗ[K] (Y → K) := {
    toFun := fun w y ↦ w (e y)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  exact action_rank_sum_le M tag b T different f h hf hh

end LogRank.AlmostMultiplierRank
