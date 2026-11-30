import proofs.LogRank.SparseErrorProtocol
import proofs.LogRank.ResidualMean

/-! Polylogarithmic total basis mass of the anchored residual suffices.
The covariance hypothesis is averaged over the entire matrix and
anchors need not depend on the column. -/

namespace LogRank.CovarianceDefectProtocol

open Matrix Finset IntegerVarianceFloor UniversalCompletion RankCutProtocol

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
variable {T : I→Type*} [∀ i,Fintype (T i)]

/-- A normalized deficit at most a/(2d) generates a nonnegative
residual of mean at most a/d. -/
theorem monochrome [Nonempty X] (M : Matrix X Y ℤ) (pat : ∀i,X→T i)
    (H : ∀i,T i→Y→ℤ) (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (s k a d h : ℕ) (pos : 0<d) (sparse : 8*a≤d)
    (deficit : (d:ℤ)*(2*∑ y,((∑ i,gap (fun x ↦ H i (pat i x) y))-gap (fun x ↦ M x y)))≤
      (a:ℤ)*((Fintype.card X:ℤ)^2*(Fintype.card Y:ℤ)))
    (budget : 16*a*s≤k*d) (labels : Fintype.card (Σ i,T i)≤s) (bits : s+1≤2^h) :
    ResidualCoverDescent.Mono M (2^(SparseErrorProtocol.exponent h k)) := by
  classical
  obtain ⟨z,small⟩ := ResidualMean.mean M pat H offset binary decomp
  let base (_ : Y) := z
  let R := ResidualUnambiguous.residual M pat H base
  have nonneg (x y) : 0≤R x y := (ResidualMean.support M pat H offset decomp base x y).1
  have rank := (ResidualUnambiguous.rank_le M pat H offset binary decomp base).trans labels
  have mass : d*(∑ x,∑ y,(R x y).toNat)≤a*(Fintype.card X*Fintype.card Y) := by
    have scaled := ((mul_le_mul_of_nonneg_left small (Int.natCast_nonneg d))).trans deficit
    change (d:ℤ)*((Fintype.card X:ℤ)*(∑ x,∑ y,R x y))≤_ at scaled
    have positive : (0:ℤ)<Fintype.card X := by exact_mod_cast Fintype.card_pos
    have result : (d:ℤ)*(∑ x,∑ y,R x y)≤(a:ℤ)*((Fintype.card X:ℤ)*(Fintype.card Y:ℤ)) := by
      apply (mul_le_mul_left positive).mp
      convert scaled using 1 <;> ring
    exact_mod_cast (show ((d*(∑ x,∑ y,(R x y).toNat):ℕ):ℤ)≤
      ((a*(Fintype.card X*Fintype.card Y):ℕ):ℤ) by
      simpa only [Nat.cast_mul,Nat.cast_sum,Int.toNat_of_nonneg (nonneg _ _)] using result)
  apply SparseErrorProtocol.of_mass M R binary (fun y ↦ M z y) (binary z)
    (ResidualUnambiguous.rowMask pat) (ResidualUnambiguous.colMask pat H base) (fun _ _ ↦ rfl)
    a d s k h pos sparse nonneg mass rank budget (by omega)

def Local (M : Matrix X Y ℤ) (h k : ℕ) : Prop :=
  ∃ (b t a d : ℕ) (pat : Fin b→X→Fin t) (H : Fin b→Fin t→Y→ℤ) (offset : Y→ℤ),
    (∀ x y,M x y=offset y+∑ i,H i (pat i x) y) ∧ 0<d ∧ 8*a≤d ∧ b*t+1≤2^h ∧
    16*a*(b*t)≤k*d ∧ (d:ℤ)*(2*∑ y,((∑ i,gap (fun x ↦ H i (pat i x) y))-gap (fun x ↦ M x y)))≤
      (a:ℤ)*((Fintype.card X:ℤ)^2*(Fintype.card Y:ℤ))

theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (h k d : ℕ)
    (rank : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),1<rk ℝ M P Q → Local (sectionMatrix M P Q) h k) :
    ∃ p : Protocol X Y,p.cost≤8*(SparseErrorProtocol.exponent h k+d+1)*(d+1)+2 ∧
      ∀ x y,p.eval x y=M x y := by
  apply ResidualCoverDescent.of_mono M binary _ d rank
  intro P Q hard
  let A := sectionMatrix M P Q
  have rowCount : 0<Fintype.card P := by
    have size := (A.map (Int.castRingHom ℝ)).rank_le_card_height
    change 1<(A.map (Int.castRingHom ℝ)).rank at hard
    omega
  letI : Nonempty P := Fintype.card_pos_iff.mp rowCount
  obtain ⟨b,t,a,den,pat,H,offset,decomp,pos,sparse,labels,fit,avg⟩ := localData P Q hard
  exact monochrome A pat H offset (fun x y ↦ binary x.val y.val) decomp (b*t) k a den h pos sparse
    avg fit (by simp) labels

end LogRank.CovarianceDefectProtocol
