import proofs.LogRank.MomentRatioProtocol
import proofs.LogRank.ProtocolRectangle

/-! Rectangles and hard submatrices for the adaptive quadratic-ratio protocol. -/

namespace LogRank.MomentRatioCorners

open Finset Matrix RankCutProtocol UniversalCompletion MultiplicativeFoldProtocol BilinearSignDimension

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The current rectangle has a short direct solution, or one of its two
ordered product matrices has rank at most K times the sign rank. -/
def Local (M : Matrix X Y ℤ) (K c : ℕ) (P : Finset X) (Q : Finset Y) : Prop :=
  let S := sectionMatrix (signMatrix M) P Q
  Solves M P Q c ∨ (moments S).rank≤K*S.rank ∨ (moments S.transpose).rank≤K*S.rank

/-- Every input rectangle has a monochromatic subrectangle with the stated
relative area. For constant K and logarithmic terminals the bound is an
inverse polynomial in the original real rank. -/
theorem rectangle (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (K c d : ℕ)
    (positive : 0<K) (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (data : ∀ P Q,1<(sectionMatrix (signMatrix M) P Q).rank → Local M K c P Q)
    (P : Finset X) (Q : Finset Y) :
    ∃ L ⊆ P,∃ T ⊆ Q,∃ b : ℤ,(∀ x∈L,∀ y∈T,M x y=b) ∧
      P.card*Q.card≤2^(4*((4*K+1)*d+max c 3)+1)*(L.card*T.card) := by
  obtain ⟨p,cost,ok⟩ := MomentRatioProtocol.protocol M binary K c d positive top data
  obtain ⟨L,subL,T,subT,b,constant,area⟩ := p.rectangle P Q
  exact ⟨L,subL,T,subT,b,fun x hx y hy ↦ (ok x y).symm.trans (constant x hx y hy),
    area.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) cost))⟩

/-- Every matrix exceeding the stated budget contains a submatrix where
both orientations have high product-rank ratios and communication still
exceeds c. The rank-ratio tests are simultaneous on this one rectangle. -/
theorem hard_section (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (K c d : ℕ)
    (positive : 0<K) (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (difficult : ¬∃ p : Protocol X Y,p.cost≤4*((4*K+1)*d+max c 3)+1 ∧ ∀ x y,p.eval x y=M x y) :
    ∃ P : Finset X,∃ Q : Finset Y, let S := sectionMatrix (signMatrix M) P Q
      K<S.rank ∧ ¬ Solves M P Q c ∧ K*S.rank<(moments S).rank ∧ K*S.rank<(moments S.transpose).rank := by
  classical
  by_contra absent
  apply difficult
  apply MomentRatioProtocol.protocol M binary K c d positive top
  intro P Q hard
  by_contra! bad
  let S := sectionMatrix (signMatrix M) P Q
  obtain ⟨no,large,other⟩ := bad
  have lower : K<S.rank := by
    by_contra! small
    have upper := MomentRatioStructure.moment_le S
    have product := Nat.mul_le_mul_right S.rank small
    change K*S.rank<(moments S).rank at large
    rw [pow_two] at upper
    omega
  exact absent ⟨P,Q,lower,no,large,other⟩

end LogRank.MomentRatioCorners
