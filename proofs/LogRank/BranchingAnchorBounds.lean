import proofs.LogRank.BranchingAnchorTable
import proofs.LogRank.BranchingAnchorMGF

/-! The recursive sign table has uniformly weak one-anchor rectangles on
both sides. The opposite side of the rectangle may be any nonempty set. -/
namespace LogRank.BranchingAnchorBounds

open Finset BranchingAnchorTable
open scoped Classical
noncomputable section

def fiber (n : ℕ) (a : Input n) (s : ℝ) := univ.filter (fun y ↦ table n a y=s)

private theorem gate (c : ℝ) {v s : ℝ} (hv : v=1 ∨ v= -1) (hs : s=1 ∨ s= -1) :
    2*(if v=s then c else 0)=c+s*v*c := by
  rcases hv with rfl|rfl <;> rcases hs with rfl|rfl <;> norm_num <;> ring

private theorem split_sum (n : ℕ) (a : Input n) (s : ℝ) (hs : s=1 ∨ s= -1) (f : Input n→ℝ) :
    2*(∑ y∈fiber n a s,f y)=(∑ y,f y)+s*∑ y,table n a y*f y := by
  simp only [fiber,Finset.sum_filter,Finset.mul_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro y _
  simpa only [mul_assoc] using gate (f y) (signs n a y) hs

theorem fiber_card (n : ℕ) (a : Input n) (s : ℝ) (hs : s=1 ∨ s= -1) :
    2*(fiber n a s).card=Fintype.card (Input n) := by
  have bal := balance n a
  have cardpos : (Fintype.card (Input n):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have zero := (div_eq_zero_iff.mp bal).resolve_right cardpos
  have h := split_sum n a s hs (fun _ ↦ 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,zero,mul_zero,add_zero] at h
  exact_mod_cast h

theorem fiber_mean (n : ℕ) (a z : Input n) (s : ℝ) (hs : s=1 ∨ s= -1) :
    (∑ y∈fiber n a s,table n z y)/((fiber n a s).card:ℝ)=s*corr n a z := by
  have cardpos : (Fintype.card (Input n):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have halves : (2:ℝ)*(fiber n a s).card=Fintype.card (Input n) := by exact_mod_cast fiber_card n a s hs
  have halfpos : ((fiber n a s).card:ℝ)≠0 := fun h ↦ cardpos (by rw [←halves,h,mul_zero])
  have zero := (div_eq_zero_iff.mp (balance n z)).resolve_right cardpos
  have h := split_sum n a s hs (table n z)
  rw [zero,zero_add] at h
  unfold corr mean
  rw [←halves]
  field_simp
  rw [←h]
  ring

/-- Actual mean of the sign table on a nonempty arbitrary row set
times one physical sign fiber of the columns. -/
def rectangleMean (n : ℕ) (R : Finset (Input n)) (a : Input n) (s : ℝ) :=
  (∑ z∈R,(∑ y∈fiber n a s,table n z y)/((fiber n a s).card:ℝ))/(R.card:ℝ)

private theorem same_mgf (n : ℕ) (t : ℝ) : BranchingAnchorTable.mgf n t=BranchingAnchorMGF.G n t := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [BranchingAnchorTable.mgf,BranchingAnchorMGF.G,ih]

/-- Bias of an arbitrary nonempty row set crossed with one physical sign
fiber. The logarithm is the logarithm of the inverse rectangle mass,
because each fiber occupies half of all columns. -/
theorem anchor_rectangle (n : ℕ) (a : Input n) (s : ℝ) (hs : s=1 ∨ s= -1)
    (R : Finset (Input n)) (nonempty : R.Nonempty) (t : ℝ)
    (lo : 0≤t) (hi : t≤1) (window : ((n:ℝ)+1)*t^2≤1) :
    t*2^n*|rectangleMean n R a s| ≤ Real.log (2*(Fintype.card (Input n):ℝ)/(R.card:ℝ)) := by
  have mg (u : ℝ) (hu : |u|≤1) (hw : ((n:ℝ)+1)*u^2≤1) :
      mean (fun z ↦ Real.exp (u*((2:ℝ)^n*corr n a z)))≤2 := by
    simp only [←mul_assoc,anchor_mgf,same_mgf]
    have easy := BranchingAnchorMGF.small_bound n u hu hw
    have den : (0:ℝ)<n+2 := by positivity
    have le : (2:ℝ)/((n:ℝ)+2)≤1 := (div_le_iff₀ den).mpr (by simp)
    linarith
  have pos := mg t (by rwa [abs_of_nonneg lo]) window
  have neg := mg (-t) (by rwa [abs_neg,abs_of_nonneg lo]) (by simpa using window)
  have bound := BranchingAnchorMGF.uniform_event (fun z ↦ (2:ℝ)^n*corr n a z) R nonempty t 2 (by norm_num) pos neg
  have ev : rectangleMean n R a s=s*((∑ z∈R,corr n a z)/(R.card:ℝ)) := by
    simp only [rectangleMean,fiber_mean n a _ s hs,←Finset.mul_sum]
    ring
  have unit : |s|=1 := by rcases hs with rfl|rfl <;> norm_num
  rw [ev,abs_mul,unit,one_mul]
  rw [←Finset.mul_sum,mul_div_assoc,abs_mul,abs_of_nonneg (by positivity : 0≤(2:ℝ)^n),←mul_assoc] at bound
  exact bound

/-- At the full moment window the prefactor is √(n+1)/2ⁿ, where
the real rank is 4ⁿ. Symmetry gives the same estimate for column anchors. -/
theorem normalized (n : ℕ) (a : Input n) (s : ℝ) (hs : s=1 ∨ s= -1)
    (R : Finset (Input n)) (nonempty : R.Nonempty) :
    (2:ℝ)^n*|rectangleMean n R a s| ≤ Real.sqrt (n+1)*
      Real.log (2*(Fintype.card (Input n):ℝ)/(R.card:ℝ)) := by
  let h := Real.sqrt ((n:ℝ)+1)
  have hone : 1≤h := (Real.one_le_sqrt).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hp : 0<h := by linarith
  have square : h^2=(n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have window : ((n:ℝ)+1)*(1/h)^2≤1 := by rw [←square]; field_simp
  have b := anchor_rectangle n a s hs R nonempty (1/h) (by positivity) ((div_le_iff₀ hp).mpr (by simpa using hone)) window
  have scale := mul_le_mul_of_nonneg_left b hp.le
  change _≤h*_
  convert scale using 1
  field_simp

end
end LogRank.BranchingAnchorBounds
