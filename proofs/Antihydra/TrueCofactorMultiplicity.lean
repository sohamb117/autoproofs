import proofs.Antihydra.TrueCofactorEqual

namespace Antihydra.TrueCofactorMultiplicity

open TrueCofactor TrueCofactorEqual GenerationDrift
open private reduce from proofs.Antihydra.TrueCofactorEqual
open private cast_y from proofs.Antihydra.TrueCofactor

private theorem logarithm {s d a b q : ℕ} (hit : evens s<evens (s+d))
    (first : y s=2^a*q) (second : y (s+d)=2^b*q) :
    ∃ k : ℕ, Real.log (quotient s d)=(k:ℝ)*Real.log 2-(d:ℝ)*Real.log 3 := by
  have small := (near s d hit).1
  obtain ⟨k,eq,_⟩ := reduce (positive s) first second (by change 1<quotient s d;linarith)
  exact ⟨k,by rw [quotient,eq,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]⟩

private theorem log_positive {s d : ℕ} (hit : evens s<evens (s+d)) :
    0<Real.log (quotient s d) := Real.log_pos (by have := (near s d hit).1;linarith)

theorem log_upper {s d : ℕ} (hit : evens s<evens (s+d)) :
    Real.log (quotient s d)<1/(y s:ℝ) := by
  have bounds := near s d hit
  exact (Real.log_le_sub_one_of_pos (by linarith [bounds.1])).trans_lt bounds.2

/-- One intervening even contributes at least 1/2 to the shifted
endpoint drift. The logarithmic gap therefore has a lower as well
as an upper estimate, both without any transcendence theorem. -/
theorem log_lower {s d : ℕ} (hit : evens s<evens (s+d)) :
    1/(2*(y (s+d):ℝ))≤Real.log (quotient s d) := by
  have endpos : (0:ℝ)<y (s+d) := by exact_mod_cast positive (s+d)
  have startpos : (0:ℝ)<y s := by exact_mod_cast positive s
  have up := (half_iff s d).2 hit
  rw [height_identity,←cast_y,←cast_y] at up
  have qpos : 0<quotient s d := by unfold quotient;positivity
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr qpos)
  rw [Real.log_inv] at b
  have inv : (quotient s d)⁻¹=(3/2:ℝ)^d*y s/y (s+d) := by simp [quotient]
  rw [inv] at b
  have lb : 1/(2*(y (s+d):ℝ))≤1-(3/2:ℝ)^d*y s/y (s+d) := by
    have eqn : 1-(3/2:ℝ)^d*y s/y (s+d)=
        ((y (s+d):ℝ)-(3/2:ℝ)^d*y s)/y (s+d) := by
      rw [sub_div,div_self (ne_of_gt endpos)]
    rw [eqn]
    calc 1/(2*(y (s+d):ℝ)) = (1/2)/(y (s+d):ℝ) := by ring
         _ ≤ _ := (div_le_div_iff_of_pos_right endpos).2 up
  linarith only [lb,b]

private theorem band {s d f : ℕ} (hit : evens s<evens (s+d)) (cap : 2*f≤y s) :
    0≤(f:ℝ)*Real.log (quotient s d) ∧ (f:ℝ)*Real.log (quotient s d)<1/2 := by
  refine ⟨mul_nonneg (by positivity) (log_positive hit).le,?_⟩
  by_cases zero : f=0
  · simp [zero]
  have fp : (0:ℝ)<f := by exact_mod_cast Nat.pos_of_ne_zero zero
  have le := mul_lt_mul_of_pos_left (log_upper hit) fp
  have ys : (0:ℝ)<y s := by exact_mod_cast positive s
  have cap' : 2*(f:ℝ)≤y s := by exact_mod_cast cap
  have half : (f:ℝ)*(1/(y s:ℝ))≤1/2 := by
    rw [mul_one_div]
    apply (div_le_iff₀ ys).2
    linarith only [cap']
  exact le.trans_le half

/-- Two sufficiently late small forms in log 2 and log 3 have the same
rational slope: their integer determinant, times log 2, lies strictly
between -1/2 and 1/2. -/
theorem collinear_between {s d u f a b c e q r : ℕ}
    (hit₁ : evens s<evens (s+d)) (hit₂ : evens u<evens (u+f))
    (ys : y s=2^a*q) (yt : y (s+d)=2^b*q)
    (yu : y u=2^c*r) (yv : y (u+f)=2^e*r)
    (hf : 2*f≤y s) (hd : 2*d≤y u) :
    (f:ℝ)*Real.log (quotient s d)=(d:ℝ)*Real.log (quotient u f) := by
  obtain ⟨k,first⟩ := logarithm hit₁ ys yt
  obtain ⟨l,second⟩ := logarithm hit₂ yu yv
  obtain ⟨lower₁,upper₁⟩ := band hit₁ hf
  obtain ⟨lower₂,upper₂⟩ := band hit₂ hd
  have identity : (f:ℝ)*Real.log (quotient s d)-(d:ℝ)*Real.log (quotient u f)=
      ((f*k:ℕ):ℝ)*Real.log 2-((d*l:ℕ):ℝ)*Real.log 2 := by
    rw [first,second]
    push_cast
    ring
  have positive : (1/2:ℝ)≤Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by positivity)
    rw [Real.log_inv] at h
    linarith
  have eq : f*k=d*l := by
    rcases lt_trichotomy (f*k) (d*l) with small|same|big
    · have step : ((f*k:ℕ):ℝ)+1≤((d*l:ℕ):ℝ) := by exact_mod_cast (show f*k+1≤d*l by omega)
      have scaled := mul_le_mul_of_nonneg_right step (by linarith : 0≤Real.log 2)
      linarith only [scaled,positive,identity,lower₁,upper₂]
    · exact same
    · have step : ((d*l:ℕ):ℝ)+1≤((f*k:ℕ):ℝ) := by exact_mod_cast (show d*l+1≤f*k by omega)
      have scaled := mul_le_mul_of_nonneg_right step (by linarith : 0≤Real.log 2)
      linarith only [scaled,positive,identity,lower₂,upper₁]
  rw [eq,sub_self] at identity
  exact sub_eq_zero.mp identity

theorem collinear {s d u f a b c e q : ℕ}
    (hit₁ : evens s<evens (s+d)) (hit₂ : evens u<evens (u+f))
    (ys : y s=2^a*q) (yt : y (s+d)=2^b*q)
    (yu : y u=2^c*q) (yv : y (u+f)=2^e*q)
    (hf : 2*f≤y s) (hd : 2*d≤y u) :
    (f:ℝ)*Real.log (quotient s d)=(d:ℝ)*Real.log (quotient u f) :=
  collinear_between hit₁ hit₂ ys yt yu yv hf hd

theorem late_height {s j : ℕ} (late : 1+6*j≤s) : 8*(2^j)^3≤y s := by
  have cmp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2^3) (by norm_num : (2:ℝ)^3≤(3/2)^6) j
  have sw : ((2:ℝ)^3)^j=((2:ℝ)^j)^3 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 3 j]
  have cmp' : ((2:ℝ)^j)^3≤(3/2:ℝ)^(6*j) := calc
    _ = ((2:ℝ)^3)^j := sw.symm
    _ ≤ _ := cmp
    _ = _ := (pow_mul _ 6 j).symm
  have mon := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3/2) late
  rw [pow_add,pow_one] at mon
  have pn : 0≤((2:ℝ)^j)^3 := by positivity
  exact_mod_cast (show (8:ℝ)*((2:ℝ)^j)^3≤y s by linarith only [cmp',mon,lower s,pn])

private theorem pair_band {s j : ℕ} (late : 1+6*j≤s) : 2*(2^j)≤y s := by
  have le := Nat.pow_le_pow_right (by decide : 0<2) (show j≤j*3 by omega)
  rw [pow_mul] at le
  have upper := late_height late
  omega

/-- No cofactor can occur at four hit-separated heights in the late
part of a dyadic prefix.  The proof uses integer determinants and
the actual one-hit height drift. -/
theorem four {j s t u v a b c d q : ℕ}
    (late : 1+6*j≤s) (ending : v≤2^j) (st : s<t) (tu : t<u) (uv : u<v)
    (hit₁ : evens s<evens t) (hit₂ : evens t<evens u) (hit₃ : evens u<evens v)
    (ys : y s=2^a*q) (yt : y t=2^b*q) (yu : y u=2^c*q) (yv : y v=2^d*q) : False := by
  have e₁ : s+(t-s)=t := by omega
  have e₂ : t+(u-t)=u := by omega
  have e₃ : u+(v-u)=v := by omega
  have h₁ : evens s<evens (s+(t-s)) := by simpa only [e₁] using hit₁
  have h₂ : evens t<evens (t+(u-t)) := by simpa only [e₂] using hit₂
  have h₃ : evens u<evens (u+(v-u)) := by simpa only [e₃] using hit₃
  have band₁ := pair_band late
  have band₃ := pair_band (s:=u) (j:=j) (by omega)
  have coll := collinear h₁ h₃ ys (by simpa only [e₁] using yt) yu
    (by simpa only [e₃] using yv) (by omega) (by omega)
  have l₁ := log_positive h₁
  have l₃ := log_positive h₃
  have small : Real.log (quotient s (t-s))≤(2^j:ℕ)*Real.log (quotient u (v-u)) := calc
    _ ≤ ((v-u:ℕ):ℝ)*Real.log (quotient s (t-s)) :=
      le_mul_of_one_le_left l₁.le (by exact_mod_cast (show 1≤v-u by omega))
    _ = _ := coll
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show t-s≤2^j by omega)) l₃.le
  have npos : (0:ℝ)<(2^j:ℕ) := by positivity
  have yp : (0:ℝ)<y u := by exact_mod_cast positive u
  have tp : (0:ℝ)<y t := by exact_mod_cast positive t
  have relative : (1:ℝ)/(2*y t)<(2^j:ℕ)/(y u:ℝ) := calc
    _ ≤ Real.log (quotient s (t-s)) := by simpa only [e₁] using log_lower h₁
    _ ≤ _ := small
    _ < _ := by simpa only [mul_one_div] using mul_lt_mul_of_pos_left (log_upper h₃) npos
  have ycomp : (y u:ℝ)<2*((2^j:ℕ):ℝ)*y t := by
    have cross := (div_lt_div_iff₀ (show 0<(2:ℝ)*y t by positivity) yp).mp relative
    linarith only [cross]
  have g := (near t (u-t) h₂).1
  have growth : 1<quotient t (u-t) := by linarith only [g]
  have yg := (lt_div_iff₀ (show 0<(3/2:ℝ)^(u-t)*y t by positivity)).mp growth
  rw [e₂,one_mul] at yg
  have powerB : (3/2:ℝ)^(u-t)<2*((2^j:ℕ):ℝ) := (mul_lt_mul_right tp).mp (yg.trans ycomp)
  have cube : (3:ℝ)^(u-t)≤((3/2:ℝ)^(u-t))^3 := by
    have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) (by norm_num : (3:ℝ)≤(3/2)^3) (u-t)
    rwa [←pow_mul,Nat.mul_comm 3 (u-t),pow_mul] at hc
  have upperC := cube.trans_lt (pow_lt_pow_left₀ powerB (by positivity) (by decide : 3≠0))
  have highnat : 3^(u-t)<(2*(2^j))^3 := by exact_mod_cast upperC
  rw [mul_pow] at highnat
  norm_num at highnat
  have middle := elementary_gap h₂ yt (by simpa only [e₂] using yu)
  have lo := late_height (s:=t) (j:=j) (by omega)
  omega

#print axioms four

end Antihydra.TrueCofactorMultiplicity
