import proofs.LogRank.MultiplicativeFoldRank

/-! If multiplication by a two-valued row label preserves the full column
family, the two row classes span disjoint eigenspaces. Their ranks add. -/

namespace LogRank.FullMultiplierRank

open Matrix Submodule

variable {X Y U V K : Type*} [Field K]

private def eigenspace (e : Y → Y) (a : K) : Submodule K (Y → K) where
  carrier := {v | ∀ y, v (e y) = a * v y}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw y
    change v (e y) + w (e y) = a * (v y + w y)
    rw [hv, hw, mul_add]
  smul_mem' := by
    intro c v hv y
    change c * v (e y) = a * (c * v y)
    rw [hv, mul_left_comm]

private abbrev rowSpace (M : Matrix X Y K) (f : U → X) :=
  span K (Set.range (fun u ↦ M.row (f u)))

private theorem rowSpace_le (M : Matrix X Y K) (f : U → X) :
    rowSpace M f ≤ span K (Set.range M.row) :=
  span_mono (by rintro _ ⟨u,rfl⟩; exact ⟨f u,rfl⟩)

private theorem within (M : Matrix X Y K) (tag : X → Bool) (b : Bool → K) (e : Y → Y)
    (relation : ∀ x y, M x (e y) = b (tag x) * M x y)
    (s : Bool) (f : U → X) (constant : ∀ u, tag (f u) = s) :
    rowSpace M f ≤ eigenspace e (b s) := by
  apply span_le.mpr
  rintro _ ⟨u,rfl⟩ y
  change M (f u) (e y) = b s * M (f u) y
  rw [relation, constant]

private theorem separate (e : Y → Y) {a b : K} (different : a ≠ b) :
    Disjoint (eigenspace e a) (eigenspace e b) := by
  apply Submodule.disjoint_def.mpr
  intro v ha hb
  funext y
  have same : a * v y = b * v y := (ha y).symm.trans (hb y)
  exact by_contra fun nz ↦ different (mul_right_cancel₀ nz same)

variable [Fintype X] [Fintype Y] [Fintype U] [Fintype V]

omit [Fintype X] in
private theorem rank_sum (M : Matrix X Y K) (tag : X → Bool) (b : Bool → K) (e : Y → Y)
    (relation : ∀ x y, M x (e y) = b (tag x) * M x y) (different : b false ≠ b true)
    (f : U → X) (h : V → X) (hf : ∀ u, tag (f u) = false) (hh : ∀ v, tag (h v) = true) :
    (M.submatrix f id).rank + (M.submatrix h id).rank =
      Module.finrank K (rowSpace M f ⊔ rowSpace M h : Submodule K (Y → K)) := by
  have dis := (separate e different).mono (within M tag b e relation false f hf)
    (within M tag b e relation true h hh)
  have eqn := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace M f) (rowSpace M h)
  rw [dis.eq_bot, finrank_bot, add_zero] at eqn
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  exact eqn.symm

/-- Any row selections with opposite labels have disjoint row spans, so
their ranks sum to at most the original rank. The column map may repeat
labels. -/
theorem rank_sum_le (M : Matrix X Y K) (tag : X → Bool) (b : Bool → K) (e : Y → Y)
    (relation : ∀ x y, M x (e y) = b (tag x) * M x y) (different : b false ≠ b true)
    (f : U → X) (h : V → X) (hf : ∀ u, tag (f u) = false) (hh : ∀ v, tag (h v) = true) :
    (M.submatrix f id).rank + (M.submatrix h id).rank ≤ M.rank := by
  rw [rank_sum M tag b e relation different f h hf hh, M.rank_eq_finrank_span_row]
  exact Submodule.finrank_mono (sup_le (rowSpace_le M f) (rowSpace_le M h))

/-- Equality holds whenever the two row selections jointly cover X. -/
theorem rank_sum_eq_of_cover (M : Matrix X Y K) (tag : X → Bool) (b : Bool → K) (e : Y → Y)
    (relation : ∀ x y, M x (e y) = b (tag x) * M x y) (different : b false ≠ b true)
    (f : U → X) (h : V → X) (hf : ∀ u, tag (f u) = false) (hh : ∀ v, tag (h v) = true)
    (cover : ∀ x, x ∈ Set.range f ∨ x ∈ Set.range h) :
    (M.submatrix f id).rank + (M.submatrix h id).rank = M.rank := by
  rw [rank_sum M tag b e relation different f h hf hh, M.rank_eq_finrank_span_row]
  apply congrArg (fun S : Submodule K (Y → K) ↦ Module.finrank K S)
  apply le_antisymm (sup_le (rowSpace_le M f) (rowSpace_le M h))
  apply span_le.mpr
  rintro _ ⟨x,rfl⟩
  rcases cover x with ⟨u,rfl⟩ | ⟨v,rfl⟩
  · exact (show rowSpace M f ≤ rowSpace M f ⊔ rowSpace M h from le_sup_left)
      (subset_span ⟨u,rfl⟩)
  · exact (show rowSpace M h ≤ rowSpace M f ⊔ rowSpace M h from le_sup_right)
      (subset_span ⟨v,rfl⟩)

/-- The ranks of the complete false and true row fibers add exactly. -/
theorem rank_sum_eq (M : Matrix X Y K) (tag : X → Bool) (b : Bool → K) (e : Y → Y)
    (relation : ∀ x y, M x (e y) = b (tag x) * M x y) (different : b false ≠ b true) :
    (M.submatrix (Subtype.val : {x // tag x = false} → X) id).rank +
      (M.submatrix (Subtype.val : {x // tag x = true} → X) id).rank = M.rank := by
  apply rank_sum_eq_of_cover M tag b e relation different _ _ (fun u ↦ u.property) (fun v ↦ v.property)
  intro x
  cases hx : tag x with
  | false => exact Or.inl ⟨⟨x,hx⟩,rfl⟩
  | true => exact Or.inr ⟨⟨x,hx⟩,rfl⟩

omit [Fintype X] in
/-- One nonzero entry guarantees a positive row-section rank. -/
theorem positive_of_entry (M : Matrix X Y K) (f : U → X) (u : U) (y : Y)
    (nz : M (f u) y ≠ 0) : 0 < (M.submatrix f id).rank := by
  by_contra! zero
  have bot : rowSpace M f = ⊥ := Submodule.finrank_eq_zero.mp
    ((M.submatrix f id).rank_eq_finrank_span_row.symm.trans (Nat.eq_zero_of_le_zero zero))
  have mem : M.row (f u) ∈ rowSpace M f := subset_span ⟨u,rfl⟩
  rw [bot, Submodule.mem_bot] at mem
  exact nz (congrFun mem y)

omit [Fintype X] in
/-- In a nowhere-zero matrix, every nonempty row selection has positive
rank if at least one column is present. -/
theorem positive_of_nowhere_zero [Nonempty U] [Nonempty Y] (M : Matrix X Y K)
    (nz : ∀ x y, M x y ≠ 0) (f : U → X) : 0 < (M.submatrix f id).rank := by
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact positive_of_entry M f u y (nz (f u) y)

end LogRank.FullMultiplierRank
