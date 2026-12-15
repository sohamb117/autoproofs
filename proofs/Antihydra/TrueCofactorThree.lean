import proofs.Antihydra.TrueCofactorRun
import proofs.Antihydra.TrueCofactorMultiplicity

namespace Antihydra.TrueCofactorThree

open TrueCofactor TrueCofactorEqual TrueCofactorRun TrueCofactorMultiplicity

private theorem large {s j : ℕ} (late : 10+10*j≤s) : (6*(2^j))^3≤y s := by
  have cmp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2^3)
    (by norm_num : (2:ℝ)^3≤(3/2)^10) j
  have sw : ((2:ℝ)^3)^j=((2:ℝ)^j)^3 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 3 j]
  rw [sw] at cmp
  conv_rhs at cmp => rw [←pow_mul]
  have mon := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3/2) late
  rw [pow_add] at mon
  have pn : 0≤((2:ℝ)^j)^3 := by positivity
  norm_num at mon
  exact_mod_cast (show (6*(2:ℝ)^j)^3≤y s by
    rw [mul_pow]
    linarith only [cmp,mon,lower s,pn])

/-- At most two late post-hit heights have any fixed odd part. This
bound uses only the actual recurrence, rational inequalities and the
integer determinant of two consecutive cofactor-return intervals. -/
theorem three {j s t u a b c q : ℕ}
    (late : 10+10*j≤s) (ending : u≤2^j) (st : s<t) (tu : t<u)
    (hit₁ : evens s<evens t) (hit₂ : evens t<evens u)
    (odd : q%2=1) (ys : y s=2^a*q) (yt : y t=2^b*q) (yu : y u=2^c*q) : False := by
  have e₁ : s+(t-s)=t := by omega
  have e₂ : t+(u-t)=u := by omega
  have h₁ : evens s<evens (s+(t-s)) := by simpa only [e₁] using hit₁
  have h₂ : evens t<evens (t+(u-t)) := by simpa only [e₂] using hit₂
  have pack₁ : 2*(2^j)≤y s := by
    have lo := large late
    have z := Nat.le_self_pow (show 3≠0 by decide) (6*(2^j))
    omega
  have pack₂ : 2*(2^j)≤y t := by
    have lo := large (s:=t) (j:=j) (by omega)
    have z := Nat.le_self_pow (show 3≠0 by decide) (6*(2^j))
    omega
  have coll := collinear h₁ h₂ ys (by simpa only [e₁] using yt) yt
    (by simpa only [e₂] using yu) (by omega) (by omega)
  have hLa := logarithmic odd ys h₁
  have hLb := logarithmic odd yt h₂
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have npos : (0:ℝ)<(2^j:ℕ) := by positivity
  have firstpos : 0≤Real.log (quotient s (t-s)) :=
    le_trans (by positivity) hLa.1
  have secondpos : 0≤Real.log (quotient t (u-t)) :=
    le_trans (by positivity) hLb.1
  have cmp : (1:ℝ)/(6*3^a*q)<(2^j:ℕ)/((3:ℝ)^b*q) := calc
    _ ≤ Real.log (quotient s (t-s)) := hLa.1
    _ ≤ ((u-t:ℕ):ℝ)*Real.log (quotient s (t-s)) :=
      le_mul_of_one_le_left firstpos (by exact_mod_cast (show 1≤u-t by omega))
    _ = _ := coll
    _ ≤ ((2^j:ℕ):ℝ)*Real.log (quotient t (u-t)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show t-s≤2^j by omega)) secondpos
    _ < _ := by simpa only [mul_one_div] using mul_lt_mul_of_pos_left hLb.2 npos
  have cross := (div_lt_div_iff₀ (show (0:ℝ)<6*3^a*q by positivity)
    (show (0:ℝ)<3^b*q by positivity)).mp cmp
  have sp : (0:ℝ)<y s := by exact_mod_cast positive s
  have r := (near s (t-s) h₁).1
  have frac : 1<quotient s (t-s) := by linarith
  have rise := (lt_div_iff₀ (show (0:ℝ)<(3/2:ℝ)^(t-s)*y s by positivity)).mp frac
  rw [one_mul,e₁] at rise
  have growth : (3/2:ℝ)^(t-s)*2^a<2^b := by
    rw [ys,yt] at rise
    push_cast at rise
    rw [←mul_assoc] at rise
    exact (mul_lt_mul_right qp).mp rise
  have mono : a≤b := by
    by_contra! fail
    have small := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) fail.le
    have one : (1:ℝ)≤(3/2:ℝ)^(t-s) := one_le_pow₀ (by norm_num)
    have big := le_mul_of_one_le_left (show (0:ℝ)≤2^a by positivity) one
    linarith only [small,big,growth]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le mono
  have cmp3 : (3:ℝ)^k<6*((2^j:ℕ):ℝ) := by
    rw [pow_add] at cross
    have h : 3^k*((3:ℝ)^a*q)<(6*((2^j:ℕ):ℝ))*(3^a*q) := by
      linarith only [cross]
    exact (mul_lt_mul_right (show (0:ℝ)<3^a*q by positivity)).mp h
  have cmp2 : (3/2:ℝ)^(t-s)<2^k := by
    rw [pow_add,mul_comm ((2:ℝ)^a)] at growth
    exact (mul_lt_mul_right (show (0:ℝ)<2^a by positivity)).mp growth
  have cap := cmp2.trans_le (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤3) k)
  have cube : (3:ℝ)^(t-s)≤((3/2:ℝ)^(t-s))^3 := by
    have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) (by norm_num : (3:ℝ)≤(3/2)^3) (t-s)
    rwa [←pow_mul,Nat.mul_comm 3 (t-s),pow_mul] at hc
  have upper := cube.trans_lt (pow_lt_pow_left₀ (cap.trans cmp3) (by positivity) (by decide : 3≠0))
  have high : 3^(t-s)<(6*(2^j))^3 := by exact_mod_cast upper
  have low := elementary_gap h₁ ys (by simpa only [e₁] using yt)
  exact (not_lt_of_ge (large late)) (low.trans high)

#print axioms three

end Antihydra.TrueCofactorThree
