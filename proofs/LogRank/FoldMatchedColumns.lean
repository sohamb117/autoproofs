import proofs.LogRank.MultiplicativeFoldRank
import proofs.LogRank.DenseArbitraryPrimeWitness

/-! Independent matched columns give an exact fold gain. Tensoring with
the order-two Hadamard matrix realizes equality in the fold bound on both
row classes for every rectangular matrix over a field of characteristic
different from two. -/

namespace LogRank.FoldMatchedColumns

open Matrix MultiplicativeFoldRank
open scoped Kronecker

variable {X Y I K : Type*} [Field K]

section Recognition

variable [Fintype I]

/-- Adding the second endpoint of every independent pair contributes one
dimension per pair. -/
theorem independent_gain (M : Matrix X Y K) (c e : I → Y)
    (indep : LinearIndependent K (paired M c e).col) :
    (paired M c e).rank - (base M c).rank = Fintype.card I := by
  have first : LinearIndependent K (base M c).col :=
    indep.comp (Sum.inl : I → I ⊕ I) Sum.inl_injective
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card indep,
    Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card first, Fintype.card_sum]
  omega

theorem full_rank_gain (M : Matrix X Y K) (c e : I → Y)
    (full : (paired M c e).rank = 2 * Fintype.card I) :
    (paired M c e).rank - (base M c).rank = Fintype.card I := by
  apply independent_gain
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (I ⊕ I) = Module.finrank K (Submodule.span K (Set.range (paired M c e).col))
  rw [← Matrix.rank_eq_finrank_span_cols, full, Fintype.card_sum, two_mul]

/-- Endpoints may be specified inside any independent family of labelled
columns. Distinct endpoints suffice, including when the family is larger
than the chosen matching. -/
theorem labelled_gain {J : Type*} (M : Matrix X Y K) (v : J → Y)
    (indep : LinearIndependent K (fun j ↦ M.col (v j))) (c e : I → J)
    (distinct : Function.Injective (Sum.elim c e)) :
    (paired M (v ∘ c) (v ∘ e)).rank - (base M (v ∘ c)).rank = Fintype.card I := by
  apply independent_gain
  convert indep.comp (Sum.elim c e) distinct using 1
  funext z
  cases z <;> rfl

variable [Fintype X]

/-- A full-rank square minor certifies independence of the original
columns, so every disjoint matching of its column labels has exact gain. -/
theorem square_minor_gain {J : Type*} [Fintype J] (M : Matrix X Y K) (u : J → X) (v : J → Y)
    (full : (M.submatrix u v).rank = Fintype.card J) (c e : I → J)
    (distinct : Function.Injective (Sum.elim c e)) :
    (paired M (v ∘ c) (v ∘ e)).rank - (base M (v ∘ c)).rank = Fintype.card I := by
  have lower : (M.submatrix u v).rank ≤ (base M v).rank :=
    IntegerRankReduction.submatrix_le (base M v) u id
  have rank_eq : (base M v).rank = Fintype.card J :=
    le_antisymm (Matrix.rank_le_card_width _) (full ▸ lower)
  apply labelled_gain M v _ c e distinct
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  exact rank_eq.symm.trans (Matrix.rank_eq_finrank_span_cols (base M v))

variable [Fintype Y]

/-- Each sign class loses at least one dimension per independent pair. -/
theorem independent_loss {U : Type*} [Fintype U] (M : Matrix X Y K) (χ : X → K)
    (c e : I → Y) (indep : LinearIndependent K (paired M c e).col)
    (relation : ∀ x i, M x (e i) = χ x * M x (c i)) (b : K) (f : U → X)
    (constant : ∀ u, χ (f u) = b) :
    (M.submatrix f id).rank + Fintype.card I ≤ M.rank := by
  have gain := independent_gain M c e indep
  have bound := rank_drop_map M χ c e relation b f constant
  have contained : (base M c).rank ≤ (paired M c e).rank :=
    IntegerRankReduction.submatrix_le (paired M c e) id (Sum.inl : I → I ⊕ I)
  omega

end Recognition

def hadamard (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K := !![1,1;1,-1]

def doubled (M : Matrix X Y K) : Matrix (X × Fin 2) (Y × Fin 2) K := M ⊗ₖ hadamard K

private theorem first_one (i : Fin 2) : hadamard K i 0 = 1 := by
  fin_cases i <;> rfl

/-- The two columns above a given original label differ by the same row
sign, independent of the original matrix. -/
theorem doubled_relation (M : Matrix X Y K) (z : X × Fin 2) (y : Y) :
    doubled M z (y,1) = hadamard K z.2 1 * doubled M z (y,0) := by
  rcases z with ⟨x,i⟩
  simp only [doubled, Matrix.kronecker_apply, first_one, mul_one, mul_comm]

/-- The doubling preserves sign-valued entries. -/
theorem doubled_square_one (M : Matrix X Y K) (square : ∀ x y, M x y * M x y = 1)
    (z : X × Fin 2) (w : Y × Fin 2) : doubled M z w * doubled M z w = 1 := by
  rcases z with ⟨x,i⟩
  rcases w with ⟨y,j⟩
  have h : hadamard K i j * hadamard K i j = 1 := by
    fin_cases i <;> fin_cases j <;> norm_num [hadamard]
  change (M x y * hadamard K i j) * (M x y * hadamard K i j) = 1
  rw [mul_mul_mul_comm, square, h, one_mul]

private theorem hadamard_rank [NeZero (2 : K)] : (hadamard K).rank = 2 := by
  have det : (hadamard K).det = -(2 : K) := by
    rw [Matrix.det_fin_two]
    change 1 * (-1 : K) - 1 * 1 = -2
    ring
  have nonsing : (hadamard K).det ≠ 0 := det ▸ neg_ne_zero.mpr (NeZero.ne _)
  simpa using Matrix.rank_of_isUnit (hadamard K)
    ((hadamard K).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr nonsing))

variable [Fintype X] [Fintype Y]

/-- If M has rank r, its Hadamard doubling has rank 2r. Its literal
column pairs have gain r, and each choice of the sign bit leaves rank r. -/
theorem doubled_fold [NeZero (2 : K)] (M : Matrix X Y K) :
    (doubled M).rank = 2 * M.rank ∧
    (paired (doubled M) (fun y ↦ (y,0)) (fun y ↦ (y,1))).rank -
      (base (doubled M) (fun y ↦ (y,0))).rank = M.rank ∧
    ∀ s : Fin 2, ((doubled M).submatrix (fun x ↦ (x,s)) id).rank = M.rank := by
  classical
  let T := doubled M
  let c (y : Y) := (y, (0 : Fin 2))
  let e (y : Y) := (y, (1 : Fin 2))
  have whole : T.rank = 2 * M.rank := by
    rw [show T = M ⊗ₖ hadamard K from rfl, DenseArbitraryPrimeWitness.rank_kronecker, hadamard_rank, mul_comm]
  have copy (s : Fin 2) : T.submatrix (fun x ↦ (x,s)) c = M := by
    ext x y
    change M x y * hadamard K s 0 = M x y
    rw [first_one, mul_one]
  have base_eq : base T c = M.submatrix Prod.fst id := by
    ext ⟨x,s⟩ y
    change M x y * hadamard K s 0 = M x y
    rw [first_one, mul_one]
  have base_rank : (base T c).rank = M.rank := by
    apply le_antisymm
    · rw [base_eq]
      exact IntegerRankReduction.submatrix_le M Prod.fst id
    · rw [← copy 0]
      exact IntegerRankReduction.submatrix_le (base T c) (fun x ↦ (x,0)) id
  let select (z : Y × Fin 2) : Y ⊕ Y := if z.2 = 0 then Sum.inl z.1 else Sum.inr z.1
  have paired_rank : (paired T c e).rank = T.rank := by
    apply le_antisymm (IntegerRankReduction.submatrix_le T id (Sum.elim c e))
    have recover : (paired T c e).submatrix id select = T := by
      ext z ⟨y,i⟩
      fin_cases i <;> rfl
    calc
      T.rank = ((paired T c e).submatrix id select).rank := congrArg Matrix.rank recover.symm
      _ ≤ _ := IntegerRankReduction.submatrix_le (paired T c e) id select
  refine ⟨whole, ?_, ?_⟩
  · change (paired T c e).rank - (base T c).rank = M.rank
    rw [paired_rank, base_rank, whole]
    omega
  · intro s
    let f (x : X) := (x,s)
    have upper := rank_drop_map T (fun z ↦ hadamard K z.2 1) c e
      (doubled_relation M) (hadamard K s 1) f (fun _ ↦ rfl)
    rw [paired_rank, base_rank, whole] at upper
    have lower : M.rank ≤ (T.submatrix f id).rank := by
      rw [← copy s]
      exact IntegerRankReduction.submatrix_le (T.submatrix f id) id c
    change (T.submatrix f id).rank = M.rank
    omega

end LogRank.FoldMatchedColumns
