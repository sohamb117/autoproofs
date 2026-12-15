import proofs.Antihydra.TrueCofactorMultiplicity
import proofs.Antihydra.TrueCofactorRun

namespace Antihydra.TrueCofactorCluster

open TrueCofactor TrueCofactorRun TrueCofactorEqual TrueCofactorMultiplicity
open private at_least_one shift from proofs.Antihydra.TrueCofactorRun
open private log_positive from proofs.Antihydra.TrueCofactorMultiplicity

/-- The first hit following an earlier post-hit start precedes the next
post-hit start, hence the first-hit indices strictly increase. -/
theorem first_before {s t a q : ℕ} (st : s<t) (intervening : evens s<evens t)
    (factor : y s=2^a*q) : s+a<t := by
  have e : s+(t-s)=t := by omega
  have h := (shift (d:=t-s) factor (by rwa [e])).1
  omega

private theorem twice_band {s j : ℕ} (late : 2*j≤s) : 2*(2^j)≤y s := by
  have base := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤(3/2)^2) j
  rw [←pow_mul] at base
  have mon := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3/2) late
  have pos : (0:ℝ)≤(2:ℝ)^j := by positivity
  exact_mod_cast (show 2*(2:ℝ)^j≤y s by linarith only [base,mon,lower s,pos])

private theorem relative_power {N s d t f a b c e q r : ℕ}
    (hit₁ : evens s<evens (s+d)) (hit₂ : evens t<evens (t+f))
    (oq : q%2=1) (orr : r%2=1)
    (ys : y s=2^a*q) (ye : y (s+d)=2^b*q)
    (yt : y t=2^c*r) (yf : y (t+f)=2^e*r)
    (band₁ : 2*f≤y s) (band₂ : 2*d≤y t)
    (npos' : 0<N) (scale : d≤N*f) (order : s+a≤t+c) :
    (3/2:ℝ)^(t+c-(s+a))<6*(N:ℕ) := by
  have coll := collinear_between hit₁ hit₂ ys ye yt yf band₁ band₂
  have fp : (0:ℝ)<f := by
    cases f with
    | zero => simp at hit₂
    | succ f => positivity
  have lp₂ := log_positive hit₂
  have npos : (0:ℝ)<(N:ℕ) := by exact_mod_cast npos'
  have scale' : (d:ℝ)≤(N:ℝ)*f := by exact_mod_cast scale
  have small : Real.log (quotient s d)≤(N:ℕ)*Real.log (quotient t f) := by
    apply (mul_le_mul_left fp).mp
    calc
      _ = (d:ℝ)*Real.log (quotient t f) := coll
      _ ≤ ((N:ℝ)*f)*Real.log (quotient t f) := mul_le_mul_of_nonneg_right scale' lp₂.le
      _ = _ := by ring
  have l₁ := (logarithmic oq ys hit₁).1
  have l₂ := (logarithmic orr yt hit₂).2
  have sa : (y (s+a):ℝ)=3^a*q := by exact_mod_cast peeled ys
  have tc : (y (t+c):ℝ)=3^c*r := by exact_mod_cast peeled yt
  have rel : (1:ℝ)/(6*y (s+a)) < (N:ℕ)/(y (t+c):ℝ) := calc
    _ ≤ Real.log (quotient s d) := by rw [sa,←mul_assoc];exact l₁
    _ ≤ _ := small
    _ < _ := by rw [tc];simpa only [mul_one_div] using mul_lt_mul_of_pos_left l₂ npos
  have ps : (0:ℝ)<y (s+a) := by exact_mod_cast positive _
  have pt : (0:ℝ)<y (t+c) := by exact_mod_cast positive _
  have ycomp : (y (t+c):ℝ)<(6*(N:ℕ))*y (s+a) := by
    have cross := (div_lt_div_iff₀ (show 0<(6:ℝ)*y (s+a) by positivity) pt).mp rel
    linarith only [cross]
  let k := t+c-(s+a)
  have endeq : s+a+k=t+c := by dsimp [k];omega
  have g := at_least_one (s+a) k
  unfold quotient at g
  have growth := (le_div_iff₀ (show 0<(3/2:ℝ)^k*y (s+a) by positivity)).mp g
  rw [endeq,one_mul] at growth
  exact (mul_lt_mul_right ps).mp (growth.trans_lt ycomp)

/-- In a dyadic prefix, the next genuine hit times of *all* starts
with a later equal cofactor cluster in a single interval of logarithmic
length. The two pairs can represent entirely different odd cofactors. -/
theorem sharp_close {j s d t f a b c e q r : ℕ}
    (late₁ : 2*j≤s) (late₂ : 2*j≤t)
    (end₁ : s+d≤2^j) (end₂ : t+f≤2^j)
    (hit₁ : evens s<evens (s+d)) (hit₂ : evens t<evens (t+f))
    (oq : q%2=1) (orr : r%2=1)
    (ys : y s=2^a*q) (ye : y (s+d)=2^b*q)
    (yt : y t=2^c*r) (yf : y (t+f)=2^e*r)
    (order : s+a≤t+c) : t+c<s+a+(2*j+5) := by
  let N := 2^j
  have band₁ := twice_band late₁
  have band₂ := twice_band late₂
  have fp : 1≤f := by
    cases f with
    | zero => simp at hit₂
    | succ f => omega
  have dn : d≤N := by dsimp [N];omega
  have scale : d≤N*f := dn.trans (Nat.le_mul_of_pos_right _ fp)
  have powerB := relative_power hit₁ hit₂ oq orr ys ye yt yf (by omega) (by omega)
    (show 0<N by dsimp [N];positivity) scale order
  let k := t+c-(s+a)
  have endeq : s+a+k=t+c := by dsimp [k];omega
  apply lt_of_not_ge
  intro far
  have dif : 2*j+5≤k := by
    rw [←endeq] at far
    exact Nat.le_of_add_le_add_left far
  have exp := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3/2) dif
  have jpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤(3/2)^2) j
  rw [←pow_mul] at jpow
  have lower : 6*(N:ℕ)≤(3/2:ℝ)^(2*j+5) := by
    rw [pow_add]
    have cast : (N:ℝ)=(2:ℝ)^j := by simp [N]
    rw [cast]
    exact (mul_le_mul (by norm_num : (6:ℝ)≤(3/2)^5) jpow (by positivity) (by positivity)).trans_eq (mul_comm ..)
  linarith only [lower,exp,powerB]

private theorem linear_height (s : ℕ) : 2*s≤y s := by
  have h := one_add_mul_sub_le_pow (by norm_num : (-1:ℝ)≤3/2) s
  exact_mod_cast (show 2*(s:ℝ)≤y s by linarith only [h,lower s,Nat.cast_nonneg (α:=ℝ) s])

private theorem length {t f c e r : ℕ} (hit : evens t<evens (t+f))
    (yt : y t=2^c*r) (yf : y (t+f)=2^e*r) : t<3*f := by
  have small := elementary_gap hit yt yf
  have sm : (y t:ℝ)<(3:ℝ)^f := by exact_mod_cast small
  have cub := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) (by norm_num : (3:ℝ)≤(3/2)^3) f
  rw [←pow_mul] at cub
  apply lt_of_not_ge
  intro late
  have mon := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3/2) late
  have pn : (0:ℝ)≤(3/2:ℝ)^t := by positivity
  linarith only [sm,cub,mon,lower t,pn]

/-- Two hit-separated points inside the terminal quarter of a prefix
cannot have the same odd cofactor. -/
theorem quarter_distinct {N s d a b q : ℕ}
    (late : 3*N≤4*s) (ending : s+d≤N) (hit : evens s<evens (s+d))
    (ys : y s=2^a*q) : y (s+d)≠2^b*q := by
  intro equal
  have gap := length hit ys equal
  omega

/-- In the terminal half of *any* prefix, all first-hit positions of
repeated cofactors fit in at most eight consecutive rounds. -/
theorem half_close {N s d t f a b c e q r : ℕ}
    (late₁ : N≤2*s) (late₂ : N≤2*t)
    (end₁ : s+d≤N) (end₂ : t+f≤N)
    (hit₁ : evens s<evens (s+d)) (hit₂ : evens t<evens (t+f))
    (oq : q%2=1) (orr : r%2=1)
    (ys : y s=2^a*q) (ye : y (s+d)=2^b*q)
    (yt : y t=2^c*r) (yf : y (t+f)=2^e*r)
    (order : s+a≤t+c) : t+c<s+a+8 := by
  have bounds₁ := linear_height s
  have bounds₂ := linear_height t
  have long := length hit₂ yt yf
  have p := relative_power hit₁ hit₂ oq orr ys ye yt yf (by omega) (by omega)
    (by decide : 0<3) (by omega) order
  apply lt_of_not_ge
  intro big
  have dif : 8≤t+c-(s+a) := by omega
  have exp := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3/2) dif
  norm_num at p exp
  linarith only [p,exp]

theorem close {j s d t f a b c e q r : ℕ}
    (late₁ : 1+6*j≤s) (late₂ : 1+6*j≤t)
    (end₁ : s+d≤2^j) (end₂ : t+f≤2^j)
    (hit₁ : evens s<evens (s+d)) (hit₂ : evens t<evens (t+f))
    (oq : q%2=1) (orr : r%2=1)
    (ys : y s=2^a*q) (ye : y (s+d)=2^b*q)
    (yt : y t=2^c*r) (yf : y (t+f)=2^e*r)
    (order : s+a≤t+c) : t+c<s+a+(2*j+5) :=
  sharp_close (by omega) (by omega) end₁ end₂ hit₁ hit₂ oq orr ys ye yt yf order

#print axioms quarter_distinct
#print axioms half_close
#print axioms sharp_close
#print axioms close

end Antihydra.TrueCofactorCluster
