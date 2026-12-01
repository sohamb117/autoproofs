import proofs.LogRank.SymmetricMomentFeatures
import proofs.LogRank.HigherSignMoments
import proofs.LogRank.DenseArbitraryPrimeWitness
import proofs.LogRank.RankProductDeficit

/-! A symmetric-power factorization of entrywise powers bounds the sum
of the row-product and column-product ranks. -/

namespace LogRank.SymmetricMomentBound

open Matrix Finset Submodule HigherSignMoments

noncomputable section

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

/-- Every row of a matrix product is a linear combination of the rows of
its right factor. This inclusion passes to all product degrees. -/
theorem rank_right (A : Matrix X I ℝ) (B : Matrix I Y ℝ) (d : ℕ) :
    (raw (A*B) d).rank ≤ (raw B d).rank := by
  classical
  have incl : span ℝ (Set.range (A*B).row) ≤ span ℝ (Set.range B.row) := by
    apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    have rep : (A*B).row x = ∑ i, A x i • B.row i := by
      ext y
      simp [Matrix.row,Matrix.mul_apply,Finset.sum_apply]
    rw [rep]
    exact (span ℝ (Set.range B.row)).sum_mem (fun i _ ↦ (span ℝ _).smul_mem _ (subset_span ⟨i,rfl⟩))
  rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row]
  exact Submodule.finrank_mono (productSpace_mono _ _ incl d)

/-- Nonzero row weights preserve the row rank. -/
private theorem scale_rank (B : Matrix I Y ℝ) (w : I → ℝ) (nz : ∀ i,w i≠0) :
    B.rank ≤ (show Matrix I Y ℝ from fun i y ↦ w i*B i y).rank := by
  let W : Matrix I Y ℝ := fun i y ↦ w i*B i y
  have bound : span ℝ (Set.range B.row) ≤ span ℝ (Set.range W.row) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply ((span ℝ (Set.range W.row)).smul_mem_iff (nz i)).mp
    exact subset_span ⟨i,rfl⟩
  rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row]
  exact Submodule.finrank_mono bound

/-- The entrywise d-th power of a matrix. -/
def entryPower (S : Matrix X Y ℝ) (d : ℕ) : Matrix X Y ℝ := fun x y ↦ (S x y)^d

/-- Even powers of a sign table are constant; odd powers reproduce the
original sign table. The upper bound also covers empty input types. -/
theorem sign_power_rank (S : Matrix X Y ℝ) (signs : ∀ x y,(S x y)^2=1) (d : ℕ) :
    (entryPower S d).rank ≤ if Even d then 1 else S.rank := by
  classical
  by_cases e : Even d
  · rw [if_pos e]
    obtain ⟨k,h⟩ := e
    let one : Matrix Unit Y ℝ := fun _ _ ↦ 1
    have rep : entryPower S d = one.submatrix (fun _ ↦ ()) id := by
      ext x y
      change (S x y)^d=1
      rw [show d=2*k by omega,pow_mul,signs,one_pow]
    rw [rep]
    exact (IntegerRankReduction.submatrix_le one _ _).trans (by simpa using one.rank_le_card_height)
  · rw [if_neg e]
    obtain ⟨k,h⟩ := Nat.not_even_iff_odd.mp e
    have rep : entryPower S d = S := by
      ext x y
      change (S x y)^d=S x y
      rw [h,pow_succ,pow_mul,signs,one_pow,one_mul]
    rw [rep]

open SymmetricMomentFeatures

/-- The row labels of this table are unordered monomials in the
coordinates of the factor matrix. -/
def featureTable (A : Matrix I Y ℝ) (d : ℕ) : Matrix (Sym I d) Y ℝ :=
  fun m y ↦ feature (A.col y) m

theorem raw_le_features (A : Matrix I Y ℝ) (d : ℕ) : (raw A d).rank ≤ (featureTable A d).rank := by
  classical
  have same : raw A d = (featureTable A d).submatrix word id := by
    ext w y
    exact (feature_word (A.col y) w).symm
  rw [same]
  exact IntegerRankReduction.submatrix_le _ _ _

/-- The two symmetric feature tables, with positive multinomial row
weights, multiply to the entrywise power of the original matrix product. -/
theorem factor_bound (A : Matrix X I ℝ) (B : Matrix I Y ℝ) (d : ℕ) :
    (raw (A*B) d).rank + (raw (A*B).transpose d).rank ≤
      (Fintype.card I+d-1).choose d + (entryPower (A*B) d).rank := by
  classical
  let L := (featureTable A.transpose d).transpose
  let R := featureTable B d
  let w (m : Sym I d) : ℝ := weight m
  let H : Matrix (Sym I d) Y ℝ := fun m y ↦ w m*R m y
  have left : (raw (A*B).transpose d).rank ≤ L.rank := by
    rw [Matrix.transpose_mul]
    exact (rank_right B.transpose A.transpose d).trans ((raw_le_features A.transpose d).trans_eq
      (featureTable A.transpose d).rank_transpose.symm)
  have nonzero (m : Sym I d) : w m≠0 := by
    change (weight m : ℝ) ≠ 0
    exact_mod_cast Nat.ne_of_gt (weight_pos m)
  have right : (raw (A*B) d).rank ≤ H.rank :=
    (rank_right A B d).trans ((raw_le_features B d).trans (scale_rank R w nonzero))
  have identity : L*H=entryPower (A*B) d := by
    ext x y
    change (∑ m : Sym I d, feature (A.row x) m*((weight m : ℝ)*feature (B.col y) m)) =
      (∑ i, (A.row x) i*(B.col y) i)^d
    rw [dot_pow (A.row x) (B.col y) d]
    apply sum_congr rfl
    intro m _
    ring
  have syl := RankProductDeficit.product L H
  rw [identity,index_card] at syl
  omega

/-- Simultaneous rank bound for the two degree-d product tables of any
real matrix, in terms of its ordinary rank and its entrywise power. -/
theorem arbitrary (S : Matrix X Y ℝ) (d : ℕ) :
    (raw S d).rank + (raw S.transpose d).rank ≤
      (S.rank+d-1).choose d + (entryPower S d).rank := by
  obtain ⟨A,B,rep⟩ := DenseArbitraryPrimeWitness.factor S
  have bound := factor_bound A B d
  rw [rep,Fintype.card_fin] at bound
  exact bound

/-- The rank of the entrywise power is at most one in even degree and
equals the ordinary sign rank in odd degree. -/
theorem sign_bound (S : Matrix X Y ℝ) (signs : ∀ x y,(S x y)^2=1) (d : ℕ) :
    (raw S d).rank + (raw S.transpose d).rank ≤
      (S.rank+d-1).choose d + (if Even d then 1 else S.rank) :=
  (arbitrary S d).trans (Nat.add_le_add_left (sign_power_rank S signs d) _)

end
end LogRank.SymmetricMomentBound
