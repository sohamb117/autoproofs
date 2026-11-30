import proofs.LogRank.ResidualUnambiguous
import proofs.LogRank.IntegerCovarianceRigid

/-! The anchored residual is a bounded nonnegative integer matrix. Its
positive entries detect exactly the pairs changing multiple blocks.
Averaging its mass over all constant anchors charges the variance deficit. -/

namespace LogRank.ResidualMean

open Finset ResidualUnambiguous IntegerVarianceFloor

variable {I X Y : Type*} [Fintype I] {T : I→Type*} [∀ i,Fintype (T i)]

private theorem small (u v : ℤ) : 0≤live u v ∧ live u v≤1 := by
  by_cases same : u=v <;> simp [live,same]

private theorem square (u v : ℤ) : live u v≤(u-v)^2 := by
  by_cases same : u=v
  · simp [live,same]
  · have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr same)
    rw [live,if_neg same]
    omega

private theorem score (M : Matrix X Y ℤ) (a : Y→X) (x : X) (y : Y) :
    0≤oriented M a x y ∧ oriented M a x y≤1 := by
  by_cases h : M x y=M (a y) y <;> simp [oriented,h]

/-- The residual is positive exactly where at least two blocks change,
and its entries lie between zero and the number of blocks. -/
theorem support (M : Matrix X Y ℤ) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (offset : Y→ℤ) (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (a : Y→X) (x : X) (y : Y) :
    0≤residual M pat H a x y ∧ residual M pat H a x y≤(Fintype.card I:ℤ) ∧
      (0<residual M pat H a x y ↔ VarianceBlockApprox.Bad (fun i z ↦ H i (pat i z) y) x (a y)) := by
  classical
  let w (i : I) := live (H i (pat i x) y) (H i (pat i (a y)) y)
  have diff : residual M pat H a x y=(∑ i,w i)-oriented M a x y := by rw [ResidualUnambiguous.residual,hits_eq]
  have cap : (∑ i,w i)≤(Fintype.card I:ℤ) := calc
    _ ≤ ∑ _ : I,(1:ℤ) := sum_le_sum (fun i _ ↦ (small ..).2)
    _ = _ := by simp
  have bit := score M a x y
  by_cases bad : VarianceBlockApprox.Bad (fun i z ↦ H i (pat i z) y) x (a y)
  · obtain ⟨i,j,ne,hi,hj⟩ := bad
    have two := sum_le_sum_of_subset_of_nonneg (f:=w) (subset_univ ({i,j}:Finset I))
      (fun t _ _ ↦ (small _ _).1)
    have hi' : w i=1 := if_neg hi
    have hj' : w j=1 := if_neg hj
    have lb : (2:ℤ)≤∑ i,w i := by simpa [ne,hi',hj'] using two
    exact ⟨by omega,by omega,⟨fun _ ↦ ⟨i,j,ne,hi,hj⟩,fun _ ↦ by omega⟩⟩
  · rw [off_bad M pat H offset decomp a x y bad]
    simp [bad]

/-- The oriented output is exactly the squared change of a Boolean entry. -/
theorem orient_square (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (a : Y→X) (x : X) (y : Y) :
    oriented M a x y=(M x y-M (a y) y)^2 := by
  rcases binary x y with lo|lo <;> rcases binary (a y) y with hi|hi <;> norm_num [oriented,lo,hi]

/-- Every nonzero integer block difference costs at least one squared unit. -/
theorem le_loss (M : Matrix X Y ℤ) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (a : Y→X) (x : X) (y : Y) :
    residual M pat H a x y≤IntegerCovarianceRigid.loss
      (fun i z ↦ H i (pat i z) y) (offset y) x (a y) := by
  have ev (z : X) : IntegerCovarianceRigid.total (fun i z ↦ H i (pat i z) y) (offset y) z=M z y :=
    (decomp z y).symm
  rw [ResidualUnambiguous.residual,hits_eq,orient_square M binary,IntegerCovarianceRigid.loss,ev,ev]
  exact sub_le_sub_right (sum_le_sum (fun i _ ↦ square _ _)) _

/-- With unit-sized block changes the pointwise loss is the residual itself. -/
theorem eq_loss (M : Matrix X Y ℤ) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (a : Y→X) (x : X) (y : Y)
    (unit : ∀ i,let d:=H i (pat i x) y-H i (pat i (a y)) y; -1≤d ∧ d≤1) :
    residual M pat H a x y=IntegerCovarianceRigid.loss
      (fun i z ↦ H i (pat i z) y) (offset y) x (a y) := by
  have ev (z : X) : IntegerCovarianceRigid.total (fun i z ↦ H i (pat i z) y) (offset y) z=M z y :=
    (decomp z y).symm
  rw [ResidualUnambiguous.residual,hits_eq,orient_square M binary,IntegerCovarianceRigid.loss,ev,ev]
  congr 1
  apply sum_congr rfl
  intro i _
  let u := H i (pat i x) y
  let v := H i (pat i (a y)) y
  have cap : -1≤u-v ∧ u-v≤1 := unit i
  change live u v=(u-v)^2
  rcases (show u-v = -1 ∨ u=v ∨ u-v=1 by omega) with d|d|d
  · have ne : u≠v := by omega
    norm_num [live,ne,d]
  · simp [live,d]
  · have ne : u≠v := by omega
    norm_num [live,ne,d]

/-- One anchor suffices for all columns: the total residual mass is at most
twice the sum of the unnormalized variance deficits divided by the row count. -/
theorem mean [Fintype X] [Fintype Y] [Nonempty X]
    (M : Matrix X Y ℤ) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y) :
    ∃ c : X,(Fintype.card X:ℤ)*(∑ x,∑ y,residual M pat H (fun _ ↦ c) x y) ≤
      2*∑ y,((∑ i,gap (fun x ↦ H i (pat i x) y))-gap (fun x ↦ M x y)) := by
  classical
  let h (y : Y) (i : I) (x : X) := H i (pat i x) y
  let R (z x : X) (y : Y) := residual M pat H (fun _ ↦ z) x y
  let mass (z : X) := ∑ x,∑ y,R z x y
  obtain ⟨c,_,minimal⟩ := (univ:Finset X).exists_min_image mass univ_nonempty
  refine ⟨c,?_⟩
  have ev (y : Y) : IntegerCovarianceRigid.total (h y) (offset y)=fun x ↦ M x y :=
    funext (fun x ↦ (decomp x y).symm)
  have byColumn (y : Y) : (∑ x,∑ z,R z x y) ≤
      2*((∑ i,gap (h y i))-gap (fun x ↦ M x y)) := by
    rw [←ev y,←IntegerCovarianceRigid.sum_loss]
    exact sum_le_sum (fun x _ ↦ sum_le_sum (fun z _ ↦ le_loss M pat H offset binary decomp (fun _ ↦ z) x y))
  calc
    _ = ∑ _z : X,mass c := by simp [mass,R]
    _ ≤ ∑ z,mass z := sum_le_sum minimal
    _ = ∑ x,∑ z,∑ y,R z x y := sum_comm
    _ = ∑ x,∑ y,∑ z,R z x y := sum_congr rfl (fun _ _ ↦ sum_comm)
    _ = ∑ y,∑ x,∑ z,R z x y := sum_comm
    _ ≤ ∑ y,2*((∑ i,gap (h y i))-gap (fun x ↦ M x y)) := sum_le_sum (fun y _ ↦ byColumn y)
    _ = _ := by rw [mul_sum]

end LogRank.ResidualMean
