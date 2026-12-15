import proofs.LogRank.IntegerCovarianceRigid
import proofs.LogRank.SignedCovarianceBlocks

/-! A Boolean column with nonnegative total cross-block covariance has
at most one varying integral block. Naming that block and the local
pattern gives a short deterministic protocol. -/

namespace LogRank.CovarianceBlockProtocol

open Finset IntegerVarianceFloor IntegerCovarianceRigid SignedCovarianceBlocks UniversalCompletion

variable {X Y I : Type*} [Fintype X] [Fintype I]

omit [Fintype I] in
private theorem diagonal (f : X→ℤ) : covariance f f=gap f := by
  simp only [covariance,gap,count,mass,pow_two]

omit [Fintype I] in
private theorem symmetric (f g : X→ℤ) : covariance f g=covariance g f := by
  simp only [covariance,mul_comm]

omit [Fintype I] in
private theorem shift (c : ℤ) (f g : X→ℤ) : covariance (fun x ↦ c+f x) g=covariance f g := by
  simp only [covariance,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  ring

private theorem sum_left (H : I→X→ℤ) (g : X→ℤ) :
    covariance (fun x ↦ ∑ i,H i x) g=∑ i,covariance (H i) g := by
  have first : (∑ x,∑ i,H i x)=∑ i,∑ x,H i x := Finset.sum_comm
  have mixed : (∑ x,(∑ i,H i x)*g x)=∑ i,∑ x,H i x*g x := by
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  unfold covariance
  rw [mixed,first,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]

/-- Ordered cross-covariances, omitting diagonal terms. -/
def cross [DecidableEq I] (H : I→X→ℤ) : ℤ :=
  ∑ i,∑ j ∈ Finset.univ.erase i,covariance (H i) (H j)

/-- The variance deficit is the negative of the total ordered
cross-covariance, independent of the constant column offset. -/
theorem variance_expansion [DecidableEq I] (H : I→X→ℤ) (c : ℤ) :
    gap (fun x ↦ c+∑ i,H i x)=(∑ i,gap (H i))+cross H := by
  let f (x : X) := ∑ i,H i x
  have allRows : covariance f f=∑ i,∑ j,covariance (H i) (H j) := by
    rw [sum_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [symmetric (H i) f,sum_left]
    exact Finset.sum_congr rfl (fun j _ ↦ symmetric (H j) (H i))
  have split (i : I) : (∑ j,covariance (H i) (H j)) =
      gap (H i)+∑ j ∈ Finset.univ.erase i,covariance (H i) (H j) := by
    rw [← diagonal]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  calc
    _ = covariance (fun x ↦ c+f x) (fun x ↦ c+f x) := (diagonal _).symm
    _ = covariance f (fun x ↦ c+f x) := shift ..
    _ = covariance (fun x ↦ c+f x) f := symmetric ..
    _ = covariance f f := shift ..
    _ = _ := by rw [allRows]; simp only [split,Finset.sum_add_distrib,cross]

/-- Boolean sums of integral block contributions always have
nonpositive total cross-covariance. A negative value controls the
number of ordered row pairs differing in multiple blocks. -/
theorem bad_le_neg_cross [DecidableEq I] (H : I→X→ℤ) (c : ℤ)
    (binary : ∀ x,total H c x=0 ∨ total H c x=1) :
    (badCount H:ℤ) ≤ -2*cross H := by
  have h := IntegerCovarianceRigid.bad_le H c binary
  have id : gap (total H c)=(∑ i,gap (H i))+cross H := variance_expansion H c
  rw [id] at h
  omega

theorem cross_nonpositive [DecidableEq I] (H : I→X→ℤ) (c : ℤ)
    (binary : ∀ x,total H c x=0 ∨ total H c x=1) : cross H≤0 := by
  have upper := bad_le_neg_cross H c binary
  have lower : (0:ℤ)≤badCount H := Int.natCast_nonneg _
  omega

/-- On an integral Boolean column, the total covariance has a
nonnegative sign precisely when every individual cross covariance
vanishes. -/
theorem zero_pairs_iff [DecidableEq I] (base : X) (H : I→X→ℤ) (c : ℤ)
    (binary : ∀ x,total H c x=0 ∨ total H c x=1) :
    0≤cross H ↔ ∀ i j,i≠j → covariance (H i) (H j)=0 := by
  constructor
  · intro h
    have e := variance_expansion H c
    have unique := IntegerCovarianceRigid.unique base H c binary (by omega)
    intro i j ne
    have const_cov (u v : I) (const : ∀ x,H u x=H u base) : covariance (H u) (H v)=0 := by
      simp only [covariance,const,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring
    by_cases left : ∀ x,H i x=H i base
    · exact const_cov i j left
    · push_neg at left
      have right : ∀ x,H j x=H j base := fun x ↦ by_contra (fun h ↦ ne (unique i j left ⟨x,h⟩))
      exact (symmetric ..).trans (const_cov j i right)
  · intro h
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j hj
    exact (h i j (Finset.ne_of_mem_erase hj).symm).symm.le

variable {T : I→Type*} [∀ i,Fintype (T i)]

/-- Column variance at least the sum of the individual block variances
forces a deterministic protocol with one block and one pattern message. -/
theorem of_variance (M : Matrix X Y ℤ) (base : X) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (variance : ∀ y,(∑ i,gap (fun x ↦ H i (pat i x) y))≤gap (fun x ↦ M x y))
    (a d : ℕ) (blocks : Fintype.card I≤2^a) (patterns : ∀ i,Fintype.card (T i)≤2^d) :
    ∃ p : Protocol X Y,p.cost≤a+d+1 ∧ ∀ x y,p.eval x y=M x y := by
  apply SignedCovarianceBlocks.protocol M base pat H offset binary decomp _ a d blocks patterns
  intro y
  have exact (x : X) := decomp x y
  apply IntegerCovarianceRigid.unique base (fun i x ↦ H i (pat i x) y) (offset y)
  · intro x
    simpa only [← exact x] using binary x y
  · simpa only [exact] using variance y

/-- Only the sum of cross-block covariances needs a sign condition. -/
theorem of_nonnegative [DecidableEq I] (M : Matrix X Y ℤ) (base : X)
    (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ) (offset : Y→ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1) (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (nonnegative : ∀ y,0≤cross (fun i x ↦ H i (pat i x) y))
    (a d : ℕ) (blocks : Fintype.card I≤2^a) (patterns : ∀ i,Fintype.card (T i)≤2^d) :
    ∃ p : Protocol X Y,p.cost≤a+d+1 ∧ ∀ x y,p.eval x y=M x y := by
  apply of_variance M base pat H offset binary decomp _ a d blocks patterns
  intro y
  have forms : (fun x ↦ M x y)=(fun x ↦ offset y+∑ i,H i (pat i x) y) := funext (fun x ↦ decomp x y)
  rw [forms,variance_expansion (fun i x ↦ H i (pat i x) y)]
  exact le_add_of_nonneg_right (nonnegative y)

/-- In particular, zero covariance for each distinct pair of blocks
suffices for the same worst-case communication bound. -/
theorem of_uncorrelated (M : Matrix X Y ℤ) (base : X) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (independent : ∀ y i j,i≠j → covariance (fun x ↦ H i (pat i x) y) (fun x ↦ H j (pat j x) y)=0)
    (a d : ℕ) (blocks : Fintype.card I≤2^a) (patterns : ∀ i,Fintype.card (T i)≤2^d) :
    ∃ p : Protocol X Y,p.cost≤a+d+1 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  apply of_nonnegative M base pat H offset binary decomp _ a d blocks patterns
  intro y
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j hj
  exact le_of_eq (independent y i j (Finset.ne_of_mem_erase hj).symm).symm

end LogRank.CovarianceBlockProtocol
