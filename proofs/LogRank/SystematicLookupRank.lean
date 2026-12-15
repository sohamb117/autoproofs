import proofs.LogRank.CodedLookup
import proofs.LogRank.OptimalSignedCompletion

/-! Symmetrizing a binary lookup table doubles its rank. If all coordinate
unit vectors occur among the words, its unsigned rectangle factorization
has the minimum possible size even when signed factors are allowed. -/

namespace LogRank.CodedLookup

open Matrix LogRank.XorCoverProtocol LogRank.FieldIndependent

variable {I Q : Type*}

/-- The word-by-coordinate block of the symmetric table. -/
def wordMatrix (K : Type*) [Zero K] [One K] (w : I → Row Q) : Matrix I Q K :=
  fun i j ↦ readBit K (w i j)

theorem table_rank_twice [Fintype I] [Fintype Q] (K : Type*) [Field K] (w : I → Row Q) :
    (table K w).rank = 2*(wordMatrix K w).rank := by
  let B := wordMatrix K w
  have split : (table K w).submatrix (Equiv.refl _) (Equiv.sumComm Q I) =
      fromBlocks B 0 0 B.transpose := by
    ext (i|q) (q'|i') <;> rfl
  have eqn := congrArg Matrix.rank split
  simpa only [rank_submatrix, FieldRankGadgets.rank_block_sum, rank_transpose, B, two_mul] using eqn

/-- Every coordinate of a vector in the kernel is read by one of the
standard-unit words. This works in any characteristic. -/
theorem systematic_rank [Fintype I] [Fintype Q] [DecidableEq Q]
    (K : Type*) [Field K] (w : I → Row Q)
    (units : ∀ j : Q, ∃ i : I, ∀ k, w i k = if k=j then 1 else 0) :
    (table K w).rank = 2*Fintype.card Q := by
  have ker : LinearMap.ker (wordMatrix K w).mulVecLin = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    funext j
    obtain ⟨i,hi⟩ := units j
    have row (k : Q) : wordMatrix K w i k = if k=j then 1 else 0 := by
      by_cases eqn : k=j <;> simp [wordMatrix, readBit, hi, eqn]
    have ev := congrFun hv i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, row, ite_mul, Finset.sum_ite_eq'] using ev
  have rank := (wordMatrix K w).mulVecLin.finrank_range_add_finrank_ker
  rw [ker, finrank_bot, add_zero, Module.finrank_pi] at rank
  rw [table_rank_twice, ← rank]
  rfl

/-- Two positive rectangles per coordinate suffice for any word family, one
for each direction of the lookup. -/
theorem unsigned_factor [Fintype Q] (w : I → Row Q) :
    ∃ L : Matrix (I ⊕ Q) (Q ⊕ Q) ℤ, ∃ R : Matrix (Q ⊕ Q) (I ⊕ Q) ℤ,
      Binary L ∧ Binary R ∧ table ℤ w = L*R := by
  classical
  let B := wordMatrix ℤ w
  let Id : Matrix Q Q ℤ := 1
  let L := fromBlocks B 0 0 Id
  let R := fromBlocks 0 Id B.transpose 0
  have hb : Binary B := by
    intro i q
    by_cases hz : w i q = 0 <;> simp [B,wordMatrix,readBit,hz]
  have hi : Binary Id := by
    intro i j
    by_cases hz : i = j <;> simp [Id, Matrix.one_apply, hz]
  refine ⟨L,R,?_,?_,?_⟩
  · rintro (i|q) (k|k)
    · exact hb i k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hi q k
  · rintro (k|k) (i|q)
    · exact Or.inl rfl
    · exact hi k q
    · exact hb i k
    · exact Or.inl rfl
  · simp only [L,R,Matrix.fromBlocks_multiply,Id,Matrix.zero_mul,Matrix.mul_zero,add_zero,
      zero_add,Matrix.one_mul,Matrix.mul_one]
    ext (i|q) (j|k) <;> rfl

theorem cast_table (K : Type*) [Ring K] (w : I → Row Q) :
    (table ℤ w).map (Int.castRingHom K) = table K w := by
  ext (i|q) (j|k) <;> simp [table, readBit, Matrix.map_apply]

/-- No shorter signed rectangle factorization of the integer table exists. -/
theorem systematic_signed_lower [Fintype I] [Fintype Q] [DecidableEq Q]
    {T : Type*} [Fintype T] (w : I → Row Q)
    (units : ∀ j : Q, ∃ i : I, ∀ k, w i k = if k=j then 1 else 0)
    (L : Matrix (I ⊕ Q) T ℤ) (R : Matrix T (I ⊕ Q) ℤ) (sign : T → Bool)
    (hf : table ℤ w = L * OptimalSignedCompletion.signedRows sign R) :
    2*Fintype.card Q ≤ Fintype.card T := by
  have bound := OptimalSignedCompletion.signed_factor_lower ℚ (table ℤ w) L R sign hf
  rwa [cast_table,systematic_rank ℚ w units] at bound

end LogRank.CodedLookup
