import proofs.LogRank.SparsePivotExponent
import proofs.LogRank.RankCutProtocol
import proofs.LogRank.IntegerRankReduction

/-! A low-rank approximation in entrywise Hamming distance is exact on a
rectangle retaining half the columns. The row loss depends on the Hamming
error density times the rank of the error matrix. -/

namespace LogRank.HammingRigidityCorners

open Matrix Finset RankCutProtocol

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K]

/-- Taking differences places every row in the sum of the two row spaces. -/
theorem rank_sub_le (M B : Matrix X Y K) : (M-B).rank ≤ M.rank+B.rank := by
  let U := Submodule.span K (Set.range M.row)
  let V := Submodule.span K (Set.range B.row)
  have sub : Submodule.span K (Set.range (M-B).row) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change M.row x - B.row x ∈ U ⊔ V
    exact (U ⊔ V).sub_mem ((show U ≤ U ⊔ V from le_sup_left) (Submodule.subset_span ⟨x,rfl⟩))
      ((show V ≤ U ⊔ V from le_sup_right) (Submodule.subset_span ⟨x,rfl⟩))
  simp only [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono sub).trans (Submodule.finrank_add_le_finrank_add_finrank U V)

variable [DecidableEq K]

/-- Number of entries where the two matrices differ. -/
def edits (M B : Matrix X Y K) : ℕ := ∑ x,(univ.filter (fun y ↦ M x y ≠ B x y)).card

/-- When the actual rank of the error is known, it controls the row loss. -/
theorem agreement (M B : Matrix X Y K) (a d k : ℕ) (den : 0<d) (sparse : 8*a≤d)
    (density : d*edits M B ≤ a*(Fintype.card X*Fintype.card Y))
    (budget : 16*a*(M-B).rank ≤ k*d) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤2^(k+1)*L.card ∧ Fintype.card Y≤2*Q.card ∧
      sectionMatrix M L Q = sectionMatrix B L Q := by
  have errors : (∑ x,SparsePivotDescent.degree (M-B) x) = edits M B := by
    simp only [SparsePivotDescent.degree,edits,Matrix.sub_apply,ne_eq,sub_eq_zero]
  obtain ⟨L,Q,hL,hQ,zero⟩ := SparsePivotExponent.corner (M-B) a d (M-B).rank k den sparse
    (errors.symm ▸ density) le_rfl budget
  refine ⟨L,Q,hL,hQ,?_⟩
  ext x y
  exact sub_eq_zero.mp (zero x.val x.property y.val y.property)

/-- An approximation of rank at most t yields an exact rank-t corner, using
only the ranks of the input and approximation to budget the error rank. -/
theorem corner (M B : Matrix X Y K) (t a d k : ℕ) (den : 0<d) (sparse : 8*a≤d)
    (approxRank : B.rank≤t) (density : d*edits M B ≤ a*(Fintype.card X*Fintype.card Y))
    (budget : 16*a*(M.rank+t)≤k*d) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤2^(k+1)*L.card ∧ Fintype.card Y≤2*Q.card ∧
      (sectionMatrix M L Q).rank≤t := by
  have r := (rank_sub_le M B).trans (Nat.add_le_add_left approxRank M.rank)
  obtain ⟨L,Q,hL,hQ,same⟩ := agreement M B a d k den sparse density ((Nat.mul_le_mul_left _ r).trans budget)
  refine ⟨L,Q,hL,hQ,?_⟩
  rw [same]
  exact (IntegerRankReduction.submatrix_le B (Subtype.val : L → X) (Subtype.val : Q → Y)).trans approxRank

end LogRank.HammingRigidityCorners
