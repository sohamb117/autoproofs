import proofs.Antihydra.Counts
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Antihydra.Counting
set_option maxHeartbeats 1600000

open Filter
open scoped Topology

private theorem raney_real {s j : ℕ} (hs : 0 < s) :
    (raney s j : ℝ) = s * (Nat.choose (3*j+s) j : ℝ) / (3*j+s) := by
  apply (eq_div_iff (by positivity : (3*(j:ℝ)+s) ≠ 0)).mpr
  rw [mul_comm]
  exact_mod_cast raney_product s j

private theorem ratio_algebra {j x z : ℝ} (hj : 0 ≤ j) (hz : z ≠ 0)
    (id : (3*j+38)*(3*j+39)*x = z*(j+1)*(2*j+38)) :
    37*x/(3*j+37)/(36*z/(3*j+39)) =
      (37/36 : ℝ)*((j+1)/(3*j+37))*((2*j+38)/(3*j+38)) := by
  have h37 : 3*j+37 ≠ 0 := by linarith
  have h38 : 3*j+38 ≠ 0 := by linarith
  have h39 : 3*j+39 ≠ 0 := by linarith
  field_simp [h37,h38,h39,hz]
  nlinarith only [congrArg (fun a : ℝ => a*(3*j+37)) id]

/-- Fraction of the 64-bit survivors that also pass 66 bits, at every
    attainable tree size from 103 nodes onwards. -/
theorem two_more_bits_ratio (j : ℕ) :
    ((passing 66 (3*j+103)).card : ℝ) / (passing 64 (3*j+103)).card =
      (37/36 : ℝ) * (((j:ℝ)+1)/(3*j+37)) * ((2*j+38)/(3*j+38)) := by
  have h64 := passing_size 64 (j+1)
  have h66 := passing_size 66 j
  rw [show remaining 64 = 36 by decide, show 64+(3*(j+1)+36)=3*j+103 by omega] at h64
  rw [show remaining 66 = 37 by decide, show 66+(3*j+37)=3*j+103 by omega] at h66
  have h64r : ((passing 64 (3*j+103)).card : ℝ)=(raney 36 (j+1) : ℝ) := by exact_mod_cast h64
  have h66r : ((passing 66 (3*j+103)).card : ℝ)=(raney 37 j : ℝ) := by exact_mod_cast h66
  let n := 3*j+37
  let x : ℝ := n.choose j
  let y : ℝ := (n+1).choose j
  let z : ℝ := (n+2).choose (j+1)
  have hz : z ≠ 0 := by
    dsimp [z,n]
    exact_mod_cast (Nat.choose_pos (by omega : j+1 ≤ 3*j+37+2)).ne'
  have h1 : (3*(j:ℝ)+39)*y = z*(j+1) := by
    have h := Nat.succ_mul_choose_eq (n+1) j
    rw [show (n+1).succ=3*j+39 by rfl] at h
    dsimp [y,z]
    rw [show n+2=3*j+39 by rfl]
    exact_mod_cast h
  have h2 : x*(3*(j:ℝ)+38) = y*(2*j+38) := by
    have h := Nat.choose_mul_succ_eq n j
    rw [show n+1-j=2*j+38 by dsimp [n]; omega] at h
    dsimp [x,y]
    rw [show 3*(j:ℝ)+38=((n+1:ℕ):ℝ) by dsimp [n]; push_cast; ring]
    exact_mod_cast h
  have id : (3*(j:ℝ)+38)*(3*j+39)*x = z*(j+1)*(2*j+38) := by
    calc _ = (3*(j:ℝ)+39)*(x*(3*j+38)) := by ring
         _ = ((3*(j:ℝ)+39)*y)*(2*j+38) := by rw [h2]; ring
         _ = _ := by rw [h1]
  rw [h66r,h64r,raney_real (by decide : 0<37),raney_real (by decide : 0<36)]
  rw [show 3*(j+1)+36=n+2 by dsimp [n]; omega]
  change (37:ℝ)*x/(3*(j:ℝ)+37)/(36*z/(3*((j+1:ℕ):ℝ)+36))=_
  push_cast
  rw [show 3*((j:ℝ)+1)+36=3*j+39 by ring]
  exact ratio_algebra (Nat.cast_nonneg j) hz id

private theorem affine_ratio_tendsto (a b c : ℝ) :
    Tendsto (fun j : ℕ => (a*(j:ℝ)+b)/(3*j+c)) atTop (𝓝 (a/3)) := by
  have hab : Tendsto (fun j : ℕ => a+b/(j:ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).add (tendsto_const_div_atTop_nhds_zero_nat b)
  have hcd : Tendsto (fun j : ℕ => 3+c/(j:ℝ)) atTop (𝓝 (3:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(3:ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat c)
  apply (hab.div hcd (by norm_num)).congr'
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hn : (j:ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  change (a+b/(j:ℝ))/(3+c/j)=(a*j+b)/(3*j+c)
  rw [show a+b/(j:ℝ)=(a*j+b)/j by field_simp,
      show 3+c/(j:ℝ)=(3*j+c)/j by field_simp]
  exact div_div_div_cancel_right₀ hn _ _

/-- Limiting fraction of 64-bit survivors that also pass the 66-bit test,
    over all sufficiently large possible tree sizes. -/
theorem two_more_bits_tendsto :
    Tendsto (fun j : ℕ => ((passing 66 (3*j+103)).card : ℝ) /
      (passing 64 (3*j+103)).card) atTop (𝓝 (37/162 : ℝ)) := by
  simp_rw [two_more_bits_ratio]
  have h := ((tendsto_const_nhds (x:=(37/36 : ℝ))).mul (affine_ratio_tendsto 1 1 37)).mul
    (affine_ratio_tendsto 2 38 38)
  norm_num at h ⊢
  exact h

private theorem positive_den {a b c : ℝ} (h : a/b=c) (hc : 0<c) : b ≠ 0 := by
  rintro rfl
  rw [div_zero] at h
  exact hc.ne' h.symm

private theorem diff_ratio {α : Type*} [DecidableEq α] {b a : Finset α}
    (h : a ⊆ b) (hb : (b.card : ℝ) ≠ 0) :
    ((b \ a).card : ℝ) / b.card = 1 - (a.card : ℝ) / b.card := by
  rw [Finset.card_sdiff h, Nat.cast_sub (Finset.card_le_card h), sub_div, div_self hb]

private theorem two_more_bits_fail_ratio (j : ℕ) :
    (((passing 64 (3*j+103) \ passing 66 (3*j+103)).card : ℝ) /
      (passing 64 (3*j+103)).card) = 1 -
      ((passing 66 (3*j+103)).card : ℝ)/(passing 64 (3*j+103)).card := by
  let N := 3*j+103
  have safe (k : ℕ) (hk : k≤99) : ¬haltedBy k 8 := by
    have h : ¬haltedBy 99 8 := by simpa using seed64_safe 0
    rintro ⟨i,hi,neg⟩
    exact h ⟨i,by omega,neg⟩
  have sub : passing 66 N ⊆ passing 64 N := by
    intro w hw
    simp only [passing,List.mem_toFinset] at hw ⊢
    obtain ⟨hlen,htree,hnum⟩ := (tested_mem (safe 66 (by decide)) w).mp hw
    apply (tested_mem (safe 64 (by decide)) w).mpr
    have hN : 66 ≤ N := by dsimp [N]; omega
    exact ⟨by omega, htree, (pow_dvd_pow 2 (by decide : 64≤66)).trans hnum⟩
  apply diff_ratio sub
  apply positive_den (two_more_bits_ratio j)
  positivity

/-- Of all trees that pass 64 bits, the proportion that fail by bit 66 tends
    to 125/162 as the tree size varies through its possible congruence class. -/
theorem two_more_bits_fail_tendsto :
    Tendsto (fun j : ℕ => ((passing 64 (3*j+103) \ passing 66 (3*j+103)).card : ℝ) /
      (passing 64 (3*j+103)).card) atTop (𝓝 (125/162 : ℝ)) := by
  simp_rw [two_more_bits_fail_ratio]
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub two_more_bits_tendsto
  rw [show (1-37/162:ℝ)=125/162 by norm_num] at h
  exact h

#print axioms two_more_bits_fail_tendsto

#print axioms two_more_bits_ratio
#print axioms two_more_bits_tendsto

private theorem raney_fact (s j : ℕ) :
    (raney (s+1) j : ℝ) = ((s:ℝ)+1) * (3*j+s).factorial /
      ((j.factorial:ℝ)*(2*j+s+1).factorial) := by
  let n := 3*j+s
  have raw := Nat.choose_mul_factorial_mul_factorial (by dsimp [n]; omega : j ≤ n+1)
  rw [show n+1-j=2*j+s+1 by dsimp [n]; omega,Nat.factorial_succ n] at raw
  let A : ℝ := (n+1).choose j
  let B : ℝ := j.factorial
  let C : ℝ := (2*j+s+1).factorial
  let D : ℝ := n.factorial
  have hc : A*B*C=((n:ℝ)+1)*D := by
    dsimp only [A,B,C,D]
    exact_mod_cast raw
  have prod := raney_product (s+1) j
  rw [show 3*j+(s+1)=n+1 by dsimp [n]; omega] at prod
  have hr : ((n:ℝ)+1)*(raney (s+1) j:ℝ)=((s:ℝ)+1)*A := by
    have cast := congrArg (fun q : ℤ => (q:ℝ)) prod
    push_cast at cast
    exact cast
  have hb : B ≠ 0 := by dsimp [B]; exact_mod_cast (Nat.factorial_pos j).ne'
  have hC : C ≠ 0 := by dsimp [C]; exact_mod_cast (Nat.factorial_pos _).ne'
  change (raney (s+1) j:ℝ)=((s:ℝ)+1)*D/(B*C)
  apply (eq_div_iff (mul_ne_zero hb hC)).mpr
  apply mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
  calc _ = (((n:ℝ)+1)*(raney (s+1) j:ℝ))*B*C := by ring
       _ = ((s:ℝ)+1)*(A*B*C) := by rw [hr]; ring
       _ = _ := by rw [hc]; ring

/-- The exact forest-to-tree fraction in ascending factorial notation. -/
theorem raney_ratio (s e f j : ℕ) (h : s+f=2*e) :
    (raney (s+1) j : ℝ) / (raney 1 (j+e) : ℝ) =
      ((s:ℝ)+1) * ((j+1).ascFactorial e : ℝ) * ((2*j+s+2).ascFactorial f : ℝ) /
      ((3*j+s+1).ascFactorial (e+f) : ℝ) := by
  rw [raney_fact,show (1:ℕ)=0+1 by rfl,raney_fact]
  simp only [Nat.cast_zero,zero_add,one_mul,Nat.add_zero]
  have h1 := Nat.factorial_mul_ascFactorial j e
  have h2 := Nat.factorial_mul_ascFactorial (2*j+s+1) f
  have h3 := Nat.factorial_mul_ascFactorial (3*j+s) (e+f)
  rw [show 2*(j+e)+1=2*j+s+1+f by omega,show 3*(j+e)=3*j+s+(e+f) by omega,
      ←h1,←h2,←h3]
  push_cast
  have hB : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have hC : ((2*j+s+1).factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hD : ((3*j+s).factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hZ : ((3*j+s+1).ascFactorial (e+f):ℝ) ≠ 0 := by exact_mod_cast (Nat.ascFactorial_pos _ _).ne'
  have hX : ((j+1).ascFactorial e:ℝ) ≠ 0 := by exact_mod_cast (Nat.ascFactorial_pos _ _).ne'
  have hY : ((2*j+s+1+1).ascFactorial f:ℝ) ≠ 0 := by exact_mod_cast (Nat.ascFactorial_pos _ _).ne'
  field_simp [hB,hC,hD,hZ,hX,hY]
  ring

private theorem affine_tendsto (a b : ℕ) :
    Tendsto (fun j : ℕ => ((a*j+b:ℕ):ℝ)/((j:ℝ)+1)) atTop (𝓝 (a:ℝ)) := by
  have small := (tendsto_const_nhds (x:=((b:ℝ)-a))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have h := (tendsto_const_nhds (x:=(a:ℝ))).add small
  rw [mul_zero,add_zero] at h
  apply h.congr
  intro j
  push_cast
  field_simp
  ring

private theorem asc_tendsto (a b k : ℕ) :
    Tendsto (fun j : ℕ => (((a*j+b).ascFactorial k : ℕ):ℝ) / ((j:ℝ)+1)^k)
      atTop (𝓝 ((a:ℝ)^k)) := by
  induction k with
  | zero => simp [Nat.ascFactorial_zero,tendsto_const_nhds]
  | succ k ih =>
    have h := (affine_tendsto a (b+k)).mul ih
    rw [pow_succ'] 
    apply h.congr
    intro j
    simp only [Pi.mul_apply,Nat.ascFactorial_succ,Nat.cast_mul,pow_succ']
    rw [Nat.add_assoc]
    exact div_mul_div_comm _ _ _ _

private theorem normalized_fraction {s x y z q : ℝ} (e f : ℕ) (hq : q ≠ 0) (hz : z ≠ 0) :
    s*(x/q^e)*(y/q^f)/(z/q^(e+f)) = s*x*y/z := by
  rw [pow_add]
  field_simp

/-- A fixed forest prefix retains a positive limiting fraction of all trees. -/
theorem raney_ratio_tendsto (s e f : ℕ) (h : s+f=2*e) :
    Tendsto (fun j : ℕ => (raney (s+1) j : ℝ) / (raney 1 (j+e) : ℝ))
      atTop (𝓝 (((s:ℝ)+1)*2^f/3^(e+f))) := by
  have num := ((tendsto_const_nhds (x:=((s:ℝ)+1))).mul (asc_tendsto 1 1 e)).mul
    (asc_tendsto 2 (s+2) f)
  have den := asc_tendsto 3 (s+1) (e+f)
  have lim := num.div den (by positivity)
  norm_num at lim
  apply lim.congr
  intro j
  rw [raney_ratio s e f j h]
  simp only [Pi.mul_apply,Pi.div_apply,one_mul,← Nat.add_assoc]
  apply normalized_fraction
  · positivity
  · exact_mod_cast (Nat.ascFactorial_pos (3*j+s) (e+f)).ne'

private theorem evens_le_rounds (k : ℕ) : evens k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [evens]; split <;> omega

/-- For every precision reached by seed 8, take the fraction of all
    size-compatible trees that pass its modular test. The limit is positive.
    No fixed precision can eliminate all asymptotically large candidates. -/
theorem passing_density (k : ℕ) (safe : ¬haltedBy k 8) :
    Tendsto (fun j : ℕ => ((passing k (k+(3*j+remaining k))).card:ℝ) /
      ((passing 0 (k+(3*j+remaining k))).card:ℝ)) atTop
      (𝓝 ((remaining k:ℝ)*2^(k-evens k)/3^k)) := by
  have hke := evens_le_rounds k
  have hs : k ≤ 3*evens k := by
    have hc : ¬credit k 8 < 0 := fun hn => safe ⟨k,le_rfl,hn⟩
    rw [credit_eq_evens] at hc
    omega
  let s := 3*evens k-k
  have hr : remaining k=s+1 := by dsimp [remaining,s]; omega
  have balance : s+(k-evens k)=2*evens k := by dsimp [s]; omega
  have lim := raney_ratio_tendsto s (evens k) (k-evens k) balance
  rw [show evens k+(k-evens k)=k by omega,show (s:ℝ)+1=(remaining k:ℝ) by exact_mod_cast hr.symm] at lim
  apply lim.congr
  intro j
  have a := passing_size k j
  have b := passing_size 0 (j+evens k)
  rw [hr] at a
  rw [show remaining 0=1 by rfl,Nat.zero_add,show 3*(j+evens k)+1=k+(3*j+remaining k) by rw [hr]; dsimp [s]; omega] at b
  have ar : ((passing k (k+(3*j+remaining k))).card:ℝ) = (raney (s+1) j:ℝ) := by
    rw [hr]
    exact_mod_cast a
  have br : ((passing 0 (k+(3*j+remaining k))).card:ℝ) = (raney 1 (j+evens k):ℝ) := by exact_mod_cast b
  rw [ar,br]

/-- Strict positivity of the all-tree limiting density at each safe prefix. -/
theorem passing_density_positive (k : ℕ) (safe : ¬haltedBy k 8) :
    0 < (remaining k:ℝ)*2^(k-evens k)/3^k := by
  have hc : ¬credit k 8<0 := fun hn => safe ⟨k,le_rfl,hn⟩
  rw [credit_eq_evens] at hc
  have hr : 0<remaining k := by unfold remaining; omega
  positivity

/-- Precision 64 has an exact positive limiting proportion even against
    all ordered ternary trees of the given size, before any modular tests. -/
theorem passing_density_at_64 :
    Tendsto (fun j : ℕ => ((passing 64 (3*j+100)).card:ℝ) /
      ((passing 0 (3*j+100)).card:ℝ)) atTop
      (𝓝 (8589934592/381520424476945831628649898809 : ℝ)) := by
  have safe99 : ¬haltedBy 99 8 := by simpa using seed64_safe 0
  have safe64 : ¬haltedBy 64 8 := by
    rintro ⟨i,hi,hc⟩
    exact safe99 ⟨i,by omega,hc⟩
  have lim := passing_density 64 safe64
  rw [show remaining 64=36 by decide, show evens 64=33 by decide] at lim
  have frac : ((36:ℕ):ℝ)*2^(64-33:ℕ)/3^64=8589934592/381520424476945831628649898809 := by norm_num
  rw [frac] at lim
  apply lim.congr
  intro j
  rw [show 64+(3*j+36)=3*j+100 by omega]

#print axioms raney_ratio
#print axioms passing_density
#print axioms passing_density_positive
#print axioms passing_density_at_64
/-- Relative to all trees, a positive limiting proportion pass 64 bits and
    fail 66 bits. Every such tree is a false candidate for the exact test. -/
theorem false_density_at_64 :
    Tendsto (fun j : ℕ => ((passing 64 (3*j+103) \ passing 66 (3*j+103)).card : ℝ) /
      (passing 0 (3*j+103)).card) atTop
      (𝓝 ((125/162:ℝ)*(8589934592/381520424476945831628649898809))) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 passing_density_at_64
  have hs : Tendsto (fun j : ℕ => ((passing 64 (3*j+103)).card:ℝ) /
      (passing 0 (3*j+103)).card) atTop (𝓝 (8589934592/381520424476945831628649898809 : ℝ)) := by
    apply h.congr
    intro j
    change ((passing 64 (3*(j+1)+100)).card:ℝ) / _ = _
    rw [show 3*(j+1)+100=3*j+103 by omega]
  apply (two_more_bits_fail_tendsto.mul hs).congr
  intro j
  have den := positive_den (two_more_bits_ratio j) (by positivity)
  exact div_mul_div_cancel₀ den

#print axioms false_density_at_64
end Antihydra.Counting
