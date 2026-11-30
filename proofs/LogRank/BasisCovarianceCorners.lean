import proofs.LogRank.ResidualCoverProtocol
import proofs.LogRank.BasisProfileCorners

/-! Boundedly many errors on a column basis can be encoded along with
a local pattern. This separates row alphabet size from the covariance
accuracy needed to clean a low-rank matrix. -/

namespace LogRank.BasisCovarianceCorners

open Matrix Finset IntegerVarianceFloor BasisErrorPatterns

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y] [Nonempty I] [Nonempty X]
variable {T : I→Type*} [∀ i,Fintype (T i)]

theorem corner (M : Matrix X Y ℤ) (pat : ∀i,X→T i)
    (H : ∀i,T i→Y→ℤ) (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (b t B k : ℕ) (blocks : Fintype.card I≤b) (patterns : ∀ i,Fintype.card (T i)≤t)
    (average : 2*(∑ y,2*((∑ i,gap (fun x ↦ H i (pat i x) y))-gap (fun x ↦ M x y)))≤(B:ℤ)*Fintype.card Y)
    (budget : 2*(M.map (Int.castRingHom ℝ)).rank*CovarianceCorners.rowErrors (Fintype.card X) B≤
      (k+1)*Fintype.card X) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤2*t*volume (M.map (Int.castRingHom ℝ)).rank k*L.card ∧
      Fintype.card Y≤(2*b)*Q.card ∧ ∀ y∈Q,∀ x∈L,∀ z∈L,M x y=M z y := by
  classical
  obtain ⟨G,density,bad⟩ := ResidualCoverProtocol.good_columns M pat H offset binary decomp B average
  let h (y : G) (i : I) (x : X) := H i (pat i x) y.val
  choose a tag E card close using fun y : G ↦ VarianceBlockApprox.approximate (h y)
  have errors (y : G) : (E y).card≤CovarianceCorners.rowErrors (Fintype.card X) B :=
    (card y).trans (Nat.add_le_add (Nat.div_le_div_right (bad y)) (Nat.sqrt_le_sqrt (bad y)))
  let A := (M.map (Int.castRingHom ℝ)).submatrix id (Subtype.val : G→Y)
  have rank : A.rank≤(M.map (Int.castRingHom ℝ)).rank := IntegerRankReduction.submatrix_le .. 
  have fit := Nat.mul_le_mul_right (CovarianceCorners.rowErrors (Fintype.card X) B) (Nat.mul_le_mul_left 2 rank)
  have values (x : X) (y : G) : A x y=0 ∨ A x y=1 := by
    change (M x y.val:ℝ)=0 ∨ (M x y.val:ℝ)=1
    rcases binary x y.val with e|e <;> simp [e]
  obtain ⟨L,Q,rows,cols,same⟩ := BasisProfileCorners.corner A values pat tag E _ b t k blocks patterns errors (by
    intro y x hx z hz matchPat
    have each (i : I) : H i (pat i x) y.val=H i (pat i z) y.val := by
      by_cases eq : i=tag y
      · subst i; rw [matchPat]
      · exact (close y x hx i eq).trans (close y z hz i eq).symm
    have eqn : M x y.val=M z y.val := by rw [decomp,decomp]; simp_rw [each]
    exact congrArg (Int.castRingHom ℝ) eqn) (fit.trans budget)
  let emb := Function.Embedding.subtype (·∈G)
  refine ⟨L,Q.map emb,rows.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (volume_mono rank k))),?_,?_⟩
  · rw [card_map]
    rw [Fintype.card_coe] at cols
    exact density.trans ((Nat.mul_le_mul_left 2 cols).trans_eq (Nat.mul_assoc ..).symm)
  · intro y hy x hx z hz
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    have eqn := same j hj x hx z hz
    change (M x j.val:ℝ)=(M z j.val:ℝ) at eqn
    exact_mod_cast eqn

end LogRank.BasisCovarianceCorners
