import proofs.Antihydra.MahlerQuarter

namespace Antihydra.GenerationDrift

open MahlerOrbit MahlerQuarter
open private bit_real from proofs.Antihydra.MahlerQuarter
open private evens_mono from proofs.Antihydra.MahlerEffective

/-- Growth of the shifted height over that predicted by exact multiplication. -/
noncomputable def drift (s l : ℕ) : ℝ := (3/2:ℝ)^l*f s-f (s+l)

def hits (s l : ℕ) := evens (s+l)-evens s

/-- Although the drift is defined using two infinite residuals, its value is
a rational expression involving only the two integer endpoint heights. -/
theorem height_identity (s l : ℕ) :
    drift s l=((height (s+l) 8:ℝ)-1)-(3/2:ℝ)^l*((height s 8:ℝ)-1) := by
  have shape (n : ℕ) : f n=xi*(3/2:ℝ)^n-((height n 8:ℝ)-1) := by
    rw [fract_eq,geometric_representation]
    ring
  rw [drift,shape,shape,pow_add]
  ring

@[simp] theorem empty (s : ℕ) : drift s 0=0 := by simp [drift]

theorem step (s l : ℕ) :
    drift s (l+1)=(3/2:ℝ)*drift s l+(evenBit (s+l):ℝ)/2 := by
  have e := bit_real (s+l)
  unfold drift
  rw [pow_succ,Nat.add_succ]
  linear_combination -e/2

private theorem hits_step (s l : ℕ) : hits s (l+1)=hits s l+evenBit (s+l) := by
  have prev := evens_mono (show s≤s+l by omega)
  unfold hits
  rw [Nat.add_succ,evens_step]
  omega

private theorem hits_le (s l : ℕ) : hits s l≤l := by
  induction l with
  | zero => simp [hits]
  | succ l ih =>
    rw [hits_step]
    rcases bit_cases (s+l) with e|e <;> omega

/-- The extremal arrangements at fixed hit count put every one at the
end or every one at the beginning of the block, respectively. -/
theorem bounds (s l : ℕ) :
    (3/2:ℝ)^(hits s l)-1≤drift s l ∧
      drift s l≤(3/2:ℝ)^l-(3/2:ℝ)^(l-hits s l) := by
  induction l with
  | zero => simp [hits]
  | succ l ih =>
    have count := hits_le s l
    have one : (1:ℝ)≤(3/2:ℝ)^(hits s l) := one_le_pow₀ (by norm_num)
    have remaining : (1:ℝ)≤(3/2:ℝ)^(l-hits s l) := one_le_pow₀ (by norm_num)
    rw [step,hits_step]
    rcases bit_cases (s+l) with e|e
    · rw [e,Nat.add_zero,show l+1-hits s l=(l-hits s l)+1 by omega,pow_succ,pow_succ]
      norm_num
      constructor <;> linarith [ih.1,ih.2]
    · rw [e,show l+1-(hits s l+1)=l-hits s l by omega,pow_succ,pow_succ]
      norm_num
      constructor <;> linarith [ih.1,ih.2]

private theorem lower_of_hit {s l : ℕ} (more : evens s<evens (s+l)) :
    1/2≤drift s l := by
  have m : 1≤hits s l := by unfold hits; omega
  have growth : (3/2:ℝ)≤(3/2:ℝ)^(hits s l) := calc
    (3/2:ℝ) = (3/2:ℝ)^1 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) m
  linarith [(bounds s l).1]

/-- Zero drift detects exactly the blocks with constant cumulative counts. -/
theorem zero_iff (s l : ℕ) : drift s l=0 ↔ evens (s+l)=evens s := by
  have mono := evens_mono (show s≤s+l by omega)
  constructor
  · intro z
    by_contra different
    have lo := lower_of_hit (s:=s) (l:=l) (by omega)
    linarith
  · intro same
    have none : hits s l=0 := by simp [hits,same]
    have both := bounds s l
    simp only [none,pow_zero,Nat.sub_zero,sub_self] at both
    exact le_antisymm both.2 both.1

/-- With at least one even height the endpoint drift jumps to one half. -/
theorem half_iff (s l : ℕ) : 1/2≤drift s l ↔ evens s<evens (s+l) := by
  constructor
  · intro lo
    by_contra! absent
    have eq := le_antisymm absent (evens_mono (show s≤s+l by omega))
    have z := (zero_iff s l).2 eq
    linarith
  · exact lower_of_hit


/-- The same drift with its denominator cleared, calculated entirely from
the two integer endpoint heights. -/
def numerator (s l : ℕ) : ℤ :=
  (2:ℤ)^l*((height (s+l) 8:ℤ)-1)-(3:ℤ)^l*((height s 8:ℤ)-1)

theorem integer_identity (s l : ℕ) : (2:ℝ)^l*drift s l=(numerator s l:ℝ) := by
  rw [height_identity,numerator]
  push_cast
  have poweq : (2:ℝ)^l*(3/2:ℝ)^l=(3:ℝ)^l := by rw [←mul_pow]; norm_num
  rw [mul_sub,←mul_assoc,poweq]

/-- A division-free test for a fertile block. -/
theorem integer_half_iff (s l : ℕ) :
    (2:ℤ)^l≤2*numerator s l ↔ evens s<evens (s+l) := by
  rw [←half_iff s l]
  have eq := integer_identity s l
  have pos : (0:ℝ)<2^l := by positivity
  have obs : (2:ℝ)^l≤2*(numerator s l:ℝ) ↔ 1/2≤drift s l := by
    constructor
    · intro lo
      have h : (2:ℝ)^l*(1/2)≤(2:ℝ)^l*drift s l := by rw [eq]; linarith
      exact (le_of_mul_le_mul_left h pos)
    · intro lo
      have h := mul_le_mul_of_nonneg_left lo pos.le
      rw [eq] at h
      linarith
  exact_mod_cast obs

#print axioms integer_identity
#print axioms integer_half_iff

#print axioms height_identity
#print axioms step
#print axioms bounds
#print axioms zero_iff
#print axioms half_iff

end Antihydra.GenerationDrift
