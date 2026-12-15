import proofs.LogRank.MinorFrequencyDescent
import proofs.LogRank.HammingRigidityCorners

/-! Low Hamming rigidity, rare nonsingular minor extensions and
inexpensive direct protocols may be used on different restrictions. -/

namespace LogRank.HammingRigidityProtocol

open Matrix Finset RankCutProtocol RankWidthDrop UniversalCompletion

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K] [DecidableEq K]

/-- The approximation need not be Boolean. The true rank of the error
matrix suffices even when both matrices have large rank. -/
def Local (M : Matrix X Y K) (k : ℕ) : Prop :=
  ∃ (B : Matrix X Y K) (a d : ℕ),2*B.rank≤M.rank ∧ 0<d ∧ 8*a≤d ∧
    d*HammingRigidityCorners.edits M B≤a*(Fintype.card X*Fintype.card Y) ∧
    16*a*(M-B).rank≤k*d

theorem of_rank_budget (M B : Matrix X Y K) (k a d : ℕ) (halve : 2*B.rank≤M.rank)
    (pos : 0<d) (sparse : 8*a≤d)
    (density : d*HammingRigidityCorners.edits M B≤a*(Fintype.card X*Fintype.card Y))
    (budget : 16*a*(M.rank+B.rank)≤k*d) : Local M k :=
  ⟨B,a,d,halve,pos,sparse,density,
    (Nat.mul_le_mul_left _ (HammingRigidityCorners.rank_sub_le M B)).trans budget⟩

theorem corner (M : Matrix X Y K) (k : ℕ) (localData : Local M k) : MinorFrequencyDescent.Half M k := by
  obtain ⟨B,a,d,halve,pos,sparse,density,budget⟩ := localData
  obtain ⟨L,Q,rows,cols,eqn⟩ := HammingRigidityCorners.agreement M B a d k pos sparse density budget
  refine ⟨L,Q,rows,cols,?_⟩
  rw [eqn]
  exact (Nat.mul_le_mul_left _ (IntegerRankReduction.submatrix_le B (Subtype.val : L→X)
    (Subtype.val : Q→Y))).trans halve

/-- Bordered-minor counts furnish the required approximation without
guessing its entries. The Schur skeleton has t-dimensional column space,
and the complement has rank exactly r−t. -/
theorem of_minors (M : Matrix X Y K) (k : ℕ) (minors : MinorFrequencyDescent.Local M k) : Local M k := by
  obtain ⟨t,a,d,A,valid,available,half,pos,sparse,mass,budget⟩ := minors
  obtain ⟨v,hv,few⟩ := BorderedMinorFrequency.select M A available a d mass
  have pivot := (mem_filter.mp (valid hv)).2
  let C := M.submatrix id v.2*(M.submatrix v.1 v.2)⁻¹
  let B := C*M.submatrix v.1 id
  have low : B.rank≤t := (Matrix.rank_mul_le_left ..).trans (C.rank_le_card_width.trans_eq (Fintype.card_fin _))
  have edit : HammingRigidityCorners.edits M B = BorderedMinorFrequency.extensions M v := by
    have support := BorderedMinorFrequency.support M v pivot
    simpa only [SparsePivotDescent.degree,Matrix.sub_apply,ne_eq,sub_eq_zero,HammingRigidityCorners.edits,B,C] using support
  have rank : (M-B).rank=M.rank-t := by
    simpa only [Fintype.card_fin] using SchurWindowRank.rank_residual M v.1 v.2 (isUnit_iff_ne_zero.mpr pivot)
  exact ⟨B,a,d,(Nat.mul_le_mul_left _ low).trans half,pos,sparse,edit.symm ▸ few,rank.symm ▸ budget⟩

/-- A section with an inexpensive direct protocol may terminate
immediately. All remaining sections require the Hamming certificate. -/
theorem protocol (K : Type*) [Field K] [DecidableEq K]
    (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (k d : ℕ)
    (rank : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),1<rk K M P Q →
      Works M P Q (k+2) ∨ Local (sectionMatrix (M.map (Int.castRingHom K)) P Q) k) :
    ∃ p : Protocol X Y,p.cost≤8*(k+d+3)*(d+1)+2 ∧ ∀ x y,p.eval x y=M x y := by
  apply MinorFrequencyDescent.of_terminals K M binary k d rank
  intro P Q hard
  exact (localData P Q hard).imp_right (corner _ k)

end LogRank.HammingRigidityProtocol
