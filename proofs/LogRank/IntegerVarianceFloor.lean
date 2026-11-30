import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For integer samples of fixed total mass, the least squared deviation
occurs when all values are the two integers bracketing their mean. -/

namespace LogRank.IntegerVarianceFloor

variable {X : Type*} [Fintype X]

def count (X : Type*) [Fintype X] : ℤ := Fintype.card X

def mass (f : X→ℤ) : ℤ := ∑ i,f i

def quotient (f : X→ℤ) : ℤ := mass f / count X

def remainder (f : X→ℤ) : ℤ := mass f % count X

def gap (f : X→ℤ) : ℤ := count X*(∑ i,(f i)^2)-(mass f)^2

theorem decompose (f : X→ℤ) : mass f=remainder f + count X*quotient f :=
  (Int.emod_add_ediv (mass f) (count X)).symm

private theorem integer_pair_nonneg (a : ℤ) : 0≤a*(a-1) := by
  by_cases h : 0<a
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Exact excess over the minimum at fixed mass. -/
theorem excess (f : X→ℤ) :
    gap f-remainder f*(count X-remainder f) =
      count X*(∑ i,(f i-quotient f)*(f i-quotient f-1)) := by
  let q := quotient f
  have total : (∑ i,(f i-q)*(f i-q-1)) =
      (∑ i,(f i)^2)-(2*q+1)*mass f+count X*(q*(q+1)) := by
    calc
      _ = ∑ i,((f i)^2-(2*q+1)*f i+q*(q+1)) := Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
          Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mass,count]
        ring
  change gap f-remainder f*(count X-remainder f)=count X*(∑ i,(f i-q)*(f i-q-1))
  rw [gap,total,decompose f]
  change count X*(∑ i,(f i)^2)-(remainder f+count X*q)^2-remainder f*(count X-remainder f) = _
  ring

theorem variance_ge [Nonempty X] (f : X→ℤ) :
    remainder f*(count X-remainder f) ≤ gap f := by
  apply sub_nonneg.mp
  rw [excess]
  apply mul_nonneg (Int.natCast_nonneg _)
  exact Finset.sum_nonneg (fun i _ ↦ integer_pair_nonneg (f i-quotient f))

private theorem count_pos [Nonempty X] : 0<count X := by
  unfold count
  exact_mod_cast (Fintype.card_pos : 0<Fintype.card X)

/-- Equality characterizes the samples supported on two consecutive
integers (or on just one of them). -/
theorem equality_iff [Nonempty X] (f : X→ℤ) :
    gap f=remainder f*(count X-remainder f) ↔
      ∀ i,f i=quotient f ∨ f i=quotient f+1 := by
  have pos : 0<count X := count_pos
  have identity := excess f
  constructor
  · intro equal
    have zero : count X*(∑ i,(f i-quotient f)*(f i-quotient f-1))=0 := by
      rw [← identity,equal,sub_self]
    have sumZero := (mul_eq_zero.mp zero).resolve_left (ne_of_gt pos)
    have every := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ integer_pair_nonneg (f i-quotient f))).mp sumZero
    intro i
    rcases mul_eq_zero.mp (every i (Finset.mem_univ _)) with h|h <;> omega
  · intro every
    have sumZero : (∑ i,(f i-quotient f)*(f i-quotient f-1))=0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases every i with h|h <;> rw [h] <;> ring
    rw [sumZero,mul_zero] at identity
    exact sub_eq_zero.mp identity

/-- Zero remainder and zero variance force every sample to equal its
integer mean. -/
theorem constant_of_zero [Nonempty X] (f : X→ℤ) (hr : remainder f=0) (hz : gap f=0) :
    ∀ i, f i=quotient f := by
  have every := (equality_iff f).mp (by simp [hr,hz])
  have total : (∑ i,(f i-quotient f))=0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change mass f-count X*quotient f=0
    rw [decompose f,hr,zero_add,sub_self]
  have nn (i : X) : 0≤f i-quotient f := by rcases every i with h|h <;> omega
  exact fun i ↦ sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ nn j)).mp total i (Finset.mem_univ _))

/-- When the mean is integral, a nonconstant vector has at least two
units of squared deviation from its mean. -/
theorem gap_ge_twice_of_zero_remainder [Nonempty X] (f : X→ℤ) (hr : remainder f=0)
    (different : ∃ i j,f i≠f j) : 2*count X≤gap f := by
  let a := ∑ i,(f i-quotient f)*(f i-quotient f-1)
  have eqn : gap f=count X*a := by simpa [hr,a] using excess f
  have nonneg : 0≤a := Finset.sum_nonneg (fun i _ ↦ integer_pair_nonneg (f i-quotient f))
  have even : (2:ℤ) ∣ a := Finset.dvd_sum (fun i _ ↦ (Int.even_mul_pred_self (f i-quotient f)).two_dvd)
  have nz : a≠0 := by
    intro z
    obtain ⟨i,j,diff⟩ := different
    have same := constant_of_zero f hr (by rw [eqn,z,mul_zero])
    exact diff ((same i).trans (same j).symm)
  obtain ⟨t,ht⟩ := even
  have low : 2≤a := by omega
  rw [eqn,mul_comm 2]
  exact mul_le_mul_of_nonneg_left low (Int.natCast_nonneg _)

/-- Among all nonconstant integer samples of size n, the variance
numerator is at least n−1. -/
theorem nonconstant_gap [Nonempty X] (f : X→ℤ) (different : ∃ i j,f i≠f j) :
    count X-1≤gap f := by
  have pos : 0<count X := count_pos
  by_cases zero : remainder f=0
  · have lower := gap_ge_twice_of_zero_remainder f zero different
    omega
  · have hn : 0≤remainder f := Int.emod_nonneg _ (ne_of_gt pos)
    have lt : remainder f<count X := Int.emod_lt_of_pos _ pos
    have prod := mul_nonneg (by omega : 0≤remainder f-1) (by omega : 0≤count X-remainder f-1)
    nlinarith [variance_ge f]

end LogRank.IntegerVarianceFloor
