import proofs.Antihydra.TrueCofactor
import proofs.Antihydra.MahlerNextEven

namespace Antihydra.TrueCofactorRun

open TrueCofactor GenerationDrift MahlerQuarter
open private cast_y from proofs.Antihydra.TrueCofactor
open private evens_mono from proofs.Antihydra.MahlerEffective

private theorem natural_step (s : ℕ) : 2*y (s+1)=3*y s+y s%2 := by
  unfold y
  have base := (TrueCofactor.positive s)
  unfold y at base
  simp only [height]
  omega

theorem peeled {s a q : ℕ} (start : y s=2^a*q) : y (s+a)=3^a*q := by
  induction a generalizing s q with
  | zero => simpa using start
  | succ a ih =>
    have step := natural_step s
    rw [start,pow_succ] at step
    have next : y (s+1)=2^a*(3*q) := by
      have form : 2^a*2*q=2*(2^a*q) := by ring
      rw [form,Nat.mul_mod_right] at step
      nlinarith only [step]
    have endv := ih next
    rw [show s+(a+1)=(s+1)+a by omega,endv,pow_succ]
    ring

private theorem scaled_start {s a q : ℕ} (start : y s=2^a*q) :
    (3/2:ℝ)^a*(y s:ℝ)=(y (s+a):ℝ) := by
  rw [start,peeled start]
  push_cast
  rw [div_pow]
  field_simp
  ring

private theorem shift {s d a q : ℕ} (start : y s=2^a*q)
    (hit : evens s<evens (s+d)) :
    a<d ∧ quotient s d=quotient (s+a) (d-a) ∧ evens (s+a)<evens ((s+a)+(d-a)) := by
  have sc := scaled_start start
  have dz := height_identity s a
  rw [←cast_y,←cast_y,sc,sub_self] at dz
  have eq := (zero_iff s a).mp dz
  have le : a<d := by
    by_contra! too
    have h := evens_mono (show s+d≤s+a by omega)
    omega
  have re : s+a+(d-a)=s+d := by omega
  have value : quotient s d=quotient (s+a) (d-a) := by
    rw [quotient,quotient,re,←sc,←mul_assoc,←pow_add,show d-a+a=d by omega]
  exact ⟨le,value,by rw [re,eq];exact hit⟩

private theorem at_least_one (s d : ℕ) : 1≤quotient s d := by
  have p : (0:ℝ)<(3/2:ℝ)^d*(y s:ℝ) := by
    have := positive s
    positivity
  have b := (bounds s d).1
  have h : (1:ℝ)≤(3/2:ℝ)^(hits s d) := one_le_pow₀ (by norm_num)
  rw [height_identity,←cast_y,←cast_y] at b
  rw [quotient,le_div_iff₀ p]
  linarith

private theorem product (s d k : ℕ) :
    quotient s (d+k)=quotient s d*quotient (s+d) k := by
  have h₁ : (0:ℝ)<y s := by exact_mod_cast positive s
  have h₂ : (0:ℝ)<y (s+d) := by exact_mod_cast positive _
  simp only [quotient,Nat.add_assoc,pow_add]
  field_simp <;> ring

/-- A genuine first hit following a power-of-two run yields positive
logarithmic discrepancy on the scale of the reciprocal odd part times 3^-a. -/
theorem logarithmic {s d a q : ℕ} (odd : q%2=1) (start : y s=2^a*q)
    (hit : evens s<evens (s+d)) :
    1/(6*(3:ℝ)^a*q)≤Real.log (quotient s d) ∧
      Real.log (quotient s d)<1/((3:ℝ)^a*q) := by
  obtain ⟨lt,eq,after⟩ := shift start hit
  have py : (0:ℝ)<y (s+a) := by exact_mod_cast positive _
  have step := natural_step (s+a)
  have od : y (s+a)%2=1 := by rw [peeled start,Nat.mul_mod,Nat.pow_mod,odd]; simp
  rw [od] at step
  have sr : 2*(y (s+a+1):ℝ)=3*(y (s+a):ℝ)+1 := by exact_mod_cast step
  have first : quotient (s+a) 1=1+1/(3*(y (s+a):ℝ)) := by
    rw [quotient,pow_one]
    field_simp
    nlinarith
  have remainder := at_least_one (s+a+1) (d-a-1)
  have monotone : quotient (s+a) 1 ≤ quotient (s+a) (d-a) := by
    conv_rhs => rw [show d-a=1+(d-a-1) by omega,product]
    exact le_mul_of_one_le_right ((at_least_one (s+a) 1).trans' (by norm_num)) remainder
  have base : 0<quotient (s+a) 1 := by linarith [at_least_one (s+a) 1]
  have logMono := Real.log_le_log base monotone
  have lv := Real.log_le_sub_one_of_pos (inv_pos.mpr base)
  rw [Real.log_inv,first] at lv
  have sy : (1:ℝ)≤y (s+a) := by exact_mod_cast positive _
  have bound : 1/(6*(y (s+a):ℝ)) ≤ Real.log (quotient (s+a) 1) := by
    rw [first]
    have neq : (1+1/(3*(y (s+a):ℝ)))⁻¹ = (3*(y (s+a):ℝ))/(3*(y (s+a):ℝ)+1) := by
      field_simp
    rw [neq] at lv
    have invb : 1/(6*(y (s+a):ℝ)) ≤ 1/(3*(y (s+a):ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have exactv : 1/(3*(y (s+a):ℝ)+1) = 1-3*(y (s+a):ℝ)/(3*(y (s+a):ℝ)+1) := by field_simp
    linarith
  have upper := (near (s+a) (d-a) after).2
  have lg := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one (at_least_one (s+a) (d-a)))
  rw [eq]
  have lo := bound.trans logMono
  rw [peeled start] at lo upper
  push_cast at lo upper
  constructor
  · simpa only [mul_assoc] using lo
  · exact lg.trans_lt upper

#print axioms logarithmic

end Antihydra.TrueCofactorRun
