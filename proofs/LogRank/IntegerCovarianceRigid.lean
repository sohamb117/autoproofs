import proofs.LogRank.IntegerVarianceFloor
import Mathlib.Tactic

/-! The variance of a Boolean sum of integer block contributions is at
most the sum of their variances. Equality forces all variation to lie
in one common block. The variance deficit counts exceptional row pairs. -/

namespace LogRank.IntegerCovarianceRigid

open Finset IntegerVarianceFloor

variable {X I : Type*} [Fintype X] [Fintype I]

def total (H : I→X→ℤ) (c : ℤ) (x : X) : ℤ := c+∑ i,H i x

def loss (H : I→X→ℤ) (c : ℤ) (x z : X) : ℤ :=
  (∑ i,(H i x-H i z)^2)-(total H c x-total H c z)^2

def Bad (H : I→X→ℤ) (x z : X) : Prop :=
  ∃ i j,i≠j ∧ H i x≠H i z ∧ H j x≠H j z

noncomputable def badCount (H : I→X→ℤ) : ℕ := by
  classical
  exact (univ.filter (fun p : X×X ↦ Bad H p.1 p.2)).card

omit [Fintype I] in
theorem pair_variance (f : X→ℤ) : (∑ x,∑ z,(f x-f z)^2)=2*gap f := by
  have e (x z : X) : (f x-f z)^2=(f x)^2-2*f x*f z+(f z)^2 := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,gap,count,mass]
  simp only [←sum_mul,←mul_sum]
  ring

theorem sum_loss (H : I→X→ℤ) (c : ℤ) :
    (∑ x,∑ z,loss H c x z)=2*((∑ i,gap (H i))-gap (total H c)) := by
  simp only [loss,sum_sub_distrib,pair_variance]
  have swap (x : X) : (∑ z,∑ i,(H i x-H i z)^2)=∑ i,∑ z,(H i x-H i z)^2 := sum_comm
  simp_rw [swap]
  rw [sum_comm]
  simp_rw [pair_variance,←mul_sum]
  ring

omit [Fintype X] in
private theorem bound_pair (H : I→X→ℤ) (c : ℤ) (binary : ∀ x,total H c x=0 ∨ total H c x=1)
    (x z : X) : 0≤loss H c x z ∧ (Bad H x z → 1≤loss H c x z) := by
  classical
  let d (i : I) := (H i x-H i z)^2
  have v (i : I) : 0≤d i := sq_nonneg _
  have diff (i : I) (h : H i x≠H i z) : 1≤d i := by
    have nz : (H i x-H i z)^2≠0 := pow_ne_zero _ (sub_ne_zero.mpr h)
    have := v i
    dsimp only [d] at *
    omega
  have scalar : (total H c x-total H c z)^2≤1 := by
    rcases binary x with a|a <;> rcases binary z with b|b <;> norm_num [a,b]
  change 0≤(∑ i,d i)-(total H c x-total H c z)^2 ∧ _
  constructor
  · by_cases same : ∀ i,H i x=H i z
    · have eqn : total H c x=total H c z := by simp [total,same]
      simpa [eqn] using sum_nonneg (s:=univ) (fun i _ ↦ v i)
    · push_neg at same
      obtain ⟨i,hi⟩ := same
      have := (diff i hi).trans (single_le_sum (fun j _ ↦ v j) (mem_univ i))
      omega
  · rintro ⟨i,j,ne,hi,hj⟩
    have lower := sum_le_sum_of_subset_of_nonneg (f:=d) (show ({i,j}:Finset I)⊆univ from subset_univ _)
      (fun t _ _ ↦ v t)
    simp [ne] at lower
    have := diff i hi
    have := diff j hj
    change 1≤(∑ i,d i)-(total H c x-total H c z)^2
    omega

/-- The number of ordered row pairs disagreeing in two or more
blocks is at most twice the unnormalized variance deficit. -/
theorem bad_le (H : I→X→ℤ) (c : ℤ) (binary : ∀ x,total H c x=0 ∨ total H c x=1) :
    (badCount H:ℤ)≤2*((∑ i,gap (H i))-gap (total H c)) := by
  classical
  rw [←sum_loss]
  calc
    _ = ∑ p : X×X,if Bad H p.1 p.2 then (1:ℤ) else 0 := by simp [badCount]
    _ = ∑ x,∑ z,if Bad H x z then (1:ℤ) else 0 := Fintype.sum_prod_type _
    _ ≤ _ := sum_le_sum (fun x _ ↦ sum_le_sum (fun z _ ↦ by
      have h := bound_pair H c binary x z
      split <;> rename_i e
      · exact h.2 e
      · exact h.1))

theorem variance_le (H : I→X→ℤ) (c : ℤ) (binary : ∀ x,total H c x=0 ∨ total H c x=1) :
    gap (total H c)≤∑ i,gap (H i) := by
  have h := bad_le H c binary
  have nonnegative : (0:ℤ)≤badCount H := Int.natCast_nonneg _
  omega

/-- Nonnegative total cross-block covariance forces every nonconstant
summand of this Boolean column to use the same block. -/
theorem unique (base : X) (H : I→X→ℤ) (c : ℤ)
    (binary : ∀ x,c+∑ i,H i x=0 ∨ c+∑ i,H i x=1)
    (variance : (∑ i,gap (H i))≤gap (fun x ↦ c+∑ i,H i x)) :
    ∀ i j,(∃ x,H i x≠H i base)→(∃ x,H j x≠H j base)→i=j := by
  classical
  have upper := bad_le H c binary
  change _≤gap (total H c) at variance
  have zero : badCount H=0 := by omega
  have none (x z : X) : ¬Bad H x z := by
    intro bad
    have m : (x,z)∈univ.filter (fun p : X×X ↦ Bad H p.1 p.2) := mem_filter.mpr ⟨mem_univ _,bad⟩
    have pos := card_pos.mpr ⟨(x,z),m⟩
    change 0<badCount H at pos
    omega
  rintro i j ⟨x,hx⟩ ⟨z,hz⟩
  by_contra ne
  have jx : H j x=H j base := by
    by_contra hj
    exact none x base ⟨i,j,ne,hx,hj⟩
  have iz : H i z=H i base := by
    by_contra hi
    exact none z base ⟨i,j,ne,hi,hz⟩
  exact none x z ⟨i,j,ne,by rwa [iz],by rwa [jx,ne_comm]⟩

end LogRank.IntegerCovarianceRigid
