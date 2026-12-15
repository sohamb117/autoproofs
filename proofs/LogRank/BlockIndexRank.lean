import proofs.LogRank.BlockIndex
import proofs.LogRank.FieldRankGadgets

/-! The symmetric block lookup matrix has rank exactly 2bn in every field.
Its integer entries also split into exactly that many unsigned rectangles. -/

namespace LogRank.BlockIndex

open Matrix LogRank.FieldIndependent

abbrev Queries (b n : ℕ) := Fin b × Fin n
abbrev Words (b n : ℕ) := Fin b × Word n
abbrev Slot (b n : ℕ) := Queries b n ⊕ Queries b n

private def lookup (K : Type*) [Zero K] [One K] (b n : ℕ) : Matrix (Words b n) (Queries b n) K :=
  fun p q ↦ if p.1 = q.1 then bit K (p.2 q.2) else 0

private def rowOrder (b n : ℕ) : Input b n ≃ Words b n ⊕ Queries b n :=
  Equiv.prodSumDistrib _ _ _

private def colOrder (b n : ℕ) : Input b n ≃ Queries b n ⊕ Words b n :=
  (rowOrder b n).trans (Equiv.sumComm _ _)

private theorem rearrange (K : Type*) [Zero K] [One K] (b n : ℕ) :
    family K b n = (fromBlocks (lookup K b n) 0 0 (lookup K b n).transpose).submatrix
      (rowOrder b n) (colOrder b n) := by
  ext ⟨i,s⟩ ⟨j,t⟩
  cases s <;> cases t <;> simp [family, localEntry, lookup, Matrix.submatrix,
    Matrix.transpose_apply, rowOrder, colOrder, eq_comm]

private theorem lookup_rank (K : Type*) [Field K] (b n : ℕ) :
    (lookup K b n).rank = b*n := by
  have h : LinearMap.ker (lookup K b n).mulVecLin = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    funext q
    have e := congrFun hv (q.1, fun j ↦ decide (j=q.2))
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, lookup, bit, Fintype.sum_prod_type,
      ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel] using e
  have k := (lookup K b n).mulVecLin.finrank_range_add_finrank_ker
  rwa [h, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at k

/-- The same rank over all fields, including characteristic two. -/
theorem family_rank (K : Type*) [Field K] (b n : ℕ) : (family K b n).rank = 2*b*n := by
  rw [rearrange, Matrix.rank_submatrix, FieldRankGadgets.rank_block_sum, Matrix.rank_transpose,
    lookup_rank]
  ring

private theorem lookup_binary (b n : ℕ) : Binary (lookup ℤ b n) := by
  intro x y
  by_cases h : x.1 = y.1 <;> cases e : x.2 y.2 <;> simp [lookup,bit,h,e]

private theorem id_binary (Q : Type*) [DecidableEq Q] : Binary (1 : Matrix Q Q ℤ) := by
  intro x y
  by_cases h : x = y <;> simp [Matrix.one_apply, h]

private theorem blocks_binary {I J M N : Type*} {A : Matrix I J ℤ} {B : Matrix M N ℤ}
    (ha : Binary A) (hb : Binary B) : Binary (fromBlocks A 0 0 B) := by
  rintro (i|i) (j|j)
  · exact ha i j
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact hb i j

/-- Each of the 2bn summands is a positive rectangle. Since its sum is
Boolean over the integers, any input belongs to at most one summand. -/
theorem unsigned_factor (b n : ℕ) :
    ∃ L : Matrix (Input b n) (Slot b n) ℤ, ∃ R : Matrix (Slot b n) (Input b n) ℤ,
      Binary L ∧ Binary R ∧ family ℤ b n = L*R := by
  let A := lookup ℤ b n
  let I : Matrix (Queries b n) (Queries b n) ℤ := 1
  let U := fromBlocks A 0 0 I
  let V := fromBlocks I 0 0 A.transpose
  let e := Equiv.refl (Slot b n)
  have u : Binary U := blocks_binary (lookup_binary b n) (id_binary _)
  have v : Binary V := blocks_binary (id_binary _) (fun i j ↦ lookup_binary b n j i)
  refine ⟨U.submatrix (rowOrder b n) e, V.submatrix e (colOrder b n),
    (fun i j ↦ u _ _), (fun i j ↦ v _ _), ?_⟩
  rw [Matrix.submatrix_mul_equiv, rearrange]
  simp [U, V, A, I, Matrix.fromBlocks_multiply]

/-- Counting the rectangles containing a given input returns its Boolean output. -/
theorem unambiguous_rectangles (b n : ℕ) :
    ∃ (P : Input b n → Slot b n → Bool) (Q : Slot b n → Input b n → Bool),
      ∀ x y, ((Finset.univ.filter (fun i ↦ P x i && Q i y)).card : ℤ) = family ℤ b n x y := by
  classical
  obtain ⟨L,R,hL,hR,h⟩ := unsigned_factor b n
  refine ⟨fun x i ↦ decide (L x i = 1), fun i y ↦ decide (R i y = 1), ?_⟩
  intro x y
  rw [← Finset.sum_boole, h, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases hL x i with hl|hl <;> rcases hR i y with hr|hr <;> simp [hl,hr]

/-- Any factorization over a field requires at least the number of slots
in the unsigned rectangle construction. -/
theorem factor_size_lower {K T : Type*} [Field K] [Fintype T] (b n : ℕ)
    (L : Matrix (Input b n) T K) (R : Matrix T (Input b n) K) (h : family K b n = L*R) :
    2*b*n ≤ Fintype.card T := by
  rw [← family_rank K b n, h]
  exact (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width

end LogRank.BlockIndex
