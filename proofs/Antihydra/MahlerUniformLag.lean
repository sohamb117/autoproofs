import proofs.Antihydra.MahlerLagCounts
import proofs.Antihydra.QuantitativeArithmetic
import Mathlib.Data.ZMod.Basic

namespace Antihydra.MahlerOrbit.UniformLag

open Finset
open private reg reg_positive height_strict from proofs.Antihydra.MahlerLagCounts
open private height_floor from proofs.Antihydra.Proof
open private norm_pow norm_two_two norm_three_three norm_nat_le from proofs.Antihydra.Subspace

def innovation (want : Bool) (h n : ℕ) : ℤ :=
  if want then 1-(p n:ℤ)-(p (n+h):ℤ) else (p n:ℤ)-(p (n+h):ℤ)

theorem innovation_support (want : Bool) (h n : ℕ) :
    (innovation want h n).natAbs = if matchAt h n = want then 1 else 0 := by
  rcases Nat.mod_two_eq_zero_or_one (height n 8) with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one (height (n+h) 8) with b | b <;>
    cases want <;> norm_num [innovation,p,matchAt,a,b]

theorem register_step (want : Bool) (h n : ℕ) :
    2*(reg want h (n+1):ℤ) = 3*(reg want h n:ℤ)+innovation want h n := by
  have le := height_strict.monotone (show n ≤ n+h by omega)
  have le' := height_strict.monotone (show n+1 ≤ n+h+1 by omega)
  change height n 8 ≤ height (n+h) 8 at le
  change height (n+1) 8 ≤ height (n+h+1) 8 at le'
  have a := (height_floor n).1
  have b := (height_floor (n+h)).1
  have c := (height_floor (n+1)).1
  have e := (height_floor (n+h+1)).1
  have eq (j : ℕ) : 2*(height (j+1) 8:ℤ)+(height j 8%2:ℕ)=3*(height j 8:ℤ) := by
    exact_mod_cast (show 2*height (j+1) 8+height j 8%2=3*height j 8 by rw [height]; omega)
  have eqn := eq n
  have eqh := eq (n+h)
  push_cast at eqn eqh
  cases want <;> simp [reg,innovation,p,show n+1+h=n+h+1 by omega]
  · rw [Nat.cast_sub le',Nat.cast_sub le]
    linarith [eqn,eqh]
  · rw [Nat.cast_sub (by omega : 1 ≤ height (n+h+1) 8+height (n+1) 8),
        Nat.cast_sub (by omega : 1 ≤ height (n+h) 8+height n 8)]
    push_cast
    linarith [eqn,eqh]

def weight (r j : ℕ) : ℕ := 2^j*3^(r-1-j)

def correction (want : Bool) (h s r : ℕ) : ℤ :=
  ∑ j ∈ range r, (weight r j:ℤ)*innovation want h (s+j)

private theorem correction_succ (want : Bool) (h s r : ℕ) :
    correction want h s (r+1) = 3*correction want h s r+2^r*innovation want h (s+r) := by
  simp only [correction,weight,sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [show r-j=(r-1-j)+1 by have := mem_range.mp hj; omega,pow_succ]
  ring

theorem window_identity (want : Bool) (h s r : ℕ) :
    2^r*(reg want h (s+r):ℤ) = 3^r*(reg want h s:ℤ)+correction want h s r := by
  induction r with
  | zero => simp [correction]
  | succ r ih =>
    rw [←Nat.add_assoc,correction_succ,pow_succ,pow_succ,show
      (2:ℤ)^r*2*(reg want h (s+r+1):ℤ) = 2^r*(2*(reg want h (s+r+1):ℤ)) by ring,
      register_step]
    linear_combination 3*ih

theorem weight_sum (r : ℕ) : (∑ j ∈ range r, weight r j) + 2^r = 3^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have rec : (∑ j ∈ range (r+1), weight (r+1) j) = 3*(∑ j ∈ range r, weight r j)+2^r := by
      simp only [weight,sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one,mul_sum]
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [show r-j=(r-1-j)+1 by have := mem_range.mp hj; omega,pow_succ]
      ring
    rw [rec,pow_succ,pow_succ]
    omega

theorem leading_lower (want : Bool) {h : ℕ} (hh : 0<h) (n : ℕ) :
    7*3^n ≤ 2^n*(2*reg want h n) := by
  have le := height_strict.monotone (show n+1 ≤ n+h by omega)
  change height (n+1) 8 ≤ height (n+h) 8 at le
  have h0 := (height_floor n).1
  have l : height n 8 - 1 ≤ 2*reg want h n := by
    rw [height] at le
    cases want <;> simp [reg] <;> omega
  exact (OrbitWindow.scaled_bounds n).1.trans (Nat.mul_le_mul_left _ l)

/-- The constants are uniform over all lags h ≤ n/2. -/
theorem register_upper (want : Bool) (h n : ℕ) (short : 2*h ≤ n) :
    (reg want h n:ℚ) ≤ 16*((15:ℚ)/8)^n := by
  have le := height_strict.monotone (show n ≤ n+h by omega)
  change height n 8 ≤ height (n+h) 8 at le
  have u : reg want h n ≤ 2*height (n+h) 8 := by cases want <;> simp [reg] <;> omega
  have a := (height_floor (n+h)).2
  have b : (height (n+h) 8:ℚ) ≤ 8*((3:ℚ)/2)^(n+h) := by
    rw [div_pow]
    have c : (2:ℚ)^(n+h)*(height (n+h) 8:ℚ) ≤ 3^(n+h)*8 := by exact_mod_cast a
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have shift : ((3:ℚ)/2)^h ≤ ((5:ℚ)/4)^n := by
    calc ((3:ℚ)/2)^h ≤ (((5:ℚ)/4)^2)^h := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((5:ℚ)/4)^(2*h) := (pow_mul _ _ _).symm
      _ ≤ ((5:ℚ)/4)^n := pow_le_pow_right₀ (by norm_num) short
  rw [pow_add] at b
  have uc : (reg want h n:ℚ) ≤ 2*(height (n+h) 8:ℚ) := by exact_mod_cast u
  have mul := mul_le_mul_of_nonneg_left shift (show 0 ≤ ((3:ℚ)/2)^n by positivity)
  rw [←mul_pow] at mul
  norm_num at mul
  linarith

def leader (want : Bool) (h n : ℕ) : ℕ := 3^n*reg want h n

theorem product_bound (want : Bool) (h n : ℕ) (short : 2*h ≤ n) :
    (leader want h n:ℚ)*padicNorm 3 (leader want h n)*
      padicNorm 2 ((leader want h n:ℚ)+(correction want h n n:ℚ))
    ≤ 16*((15:ℚ)/16)^n := by
  let u := reg want h n
  let v := reg want h (n+n)
  have id : (leader want h n:ℚ)+(correction want h n n:ℚ) = 2^n*(v:ℚ) := by
    unfold leader
    exact_mod_cast (window_identity want h n n).symm
  have b3 : padicNorm 3 (leader want h n) ≤ ((3:ℚ)⁻¹)^n := by
    unfold leader
    push_cast
    rw [padicNorm.mul,norm_pow,norm_three_three]
    exact mul_le_of_le_one_right (by positivity) (norm_nat_le _ _)
  have b2 : padicNorm 2 ((2:ℚ)^n*v) ≤ ((2:ℚ)⁻¹)^n := by
    rw [padicNorm.mul,norm_pow,norm_two_two]
    exact mul_le_of_le_one_right (by positivity) (norm_nat_le _ _)
  rw [id]
  calc _ ≤ (leader want h n:ℚ)*((3:ℚ)⁻¹)^n*((2:ℚ)⁻¹)^n := by
              gcongr
        _ = (reg want h n:ℚ)*((2:ℚ)⁻¹)^n := by
              simp [leader,inv_pow]
              field_simp
        _ ≤ (16*((15:ℚ)/8)^n)*((2:ℚ)⁻¹)^n :=
              mul_le_mul_of_nonneg_right (register_upper want h n short) (by positivity)
        _ = _ := by rw [mul_assoc,←mul_pow]; norm_num

theorem leader_upper (want : Bool) (h n : ℕ) (short : 2*h ≤ n) :
    (leader want h n:ℚ) ≤ 16*((45:ℚ)/8)^n := by
  have H := mul_le_mul_of_nonneg_left (register_upper want h n short)
    (show 0 ≤ (3:ℚ)^n by positivity)
  calc (leader want h n:ℚ) ≤ 3^n*(16*((15:ℚ)/8)^n) := by simpa [leader] using H
       _ = 16*(3^n*((15:ℚ)/8)^n) := by ring
       _ = _ := by rw [←mul_pow]; norm_num

/-- Fixed power saving for the unnormalized product with B itself as a height bound. -/
theorem uniform_saving (want : Bool) (h n : ℕ) (short : 2*h ≤ n) (big : 100 ≤ n) :
    ((leader want h n:ℚ)*padicNorm 3 (leader want h n)*
      padicNorm 2 ((leader want h n:ℚ)+(correction want h n n:ℚ)))^64*
      (leader want h n:ℚ) ≤ 1 := by
  have H := product_bound want h n short
  have cap := leader_upper want h n short
  calc _ ≤ (16*((15:ℚ)/16)^n)^64*(16*((45:ℚ)/8)^n) := by gcongr
       _ = 16^65*(((15:ℚ)/16)^64*(45/8))^n := by
             rw [mul_pow,mul_pow,←pow_mul, Nat.mul_comm n 64,pow_mul]; ring
       _ ≤ 16^65*((1:ℚ)/8)^n := by gcongr; norm_num
       _ ≤ 16^65*((1:ℚ)/8)^100 := by
             apply mul_le_mul_of_nonneg_left _ (by positivity)
             exact pow_le_pow_of_le_one (by norm_num) (by norm_num) big
       _ ≤ _ := by norm_num


/-- Distinct signed weights have distinct 2-adic orders. Thus no nonempty
    subset of the nonzero tail coordinates can vanish. -/
theorem signed_tail_nonzero (r : ℕ) {S : Finset ℕ} (hs : S.Nonempty)
    (c : ℕ → ℤ) (hc : ∀ j ∈ S, c j = 1 ∨ c j = -1) :
    (∑ j ∈ S, (weight r j:ℤ)*c j) ≠ 0 := by
  let a := S.min' hs
  have ha : a ∈ S := S.min'_mem hs
  have le (j : ℕ) (hj : j ∈ S) : a ≤ j := S.min'_le _ hj
  let y (j : ℕ) : ℤ := 2^(j-a)*3^(r-1-j)*c j
  have factor : (∑ j ∈ S, (weight r j:ℤ)*c j) = 2^a*(∑ j ∈ S, y j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have id : j = a+(j-a) := by have := le j hj; omega
    simp only [y,weight,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [show (2:ℤ)^j = 2^a*2^(j-a) by rw [←pow_add,←id]]
    ring
  have residues (j : ℕ) (hj : j ∈ S) :
      (y j : ZMod 2) = if j=a then 1 else 0 := by
    by_cases eq : j=a
    · subst j
      rcases hc a ha with H | H <;>
        simp [y,H,show (3:ZMod 2)=1 by decide]
    · have nz : j-a ≠ 0 := by have := le j hj; omega
      simp [y,eq,show (2:ZMod 2)=0 by decide,nz]
  intro zero
  rw [factor] at zero
  have yz := (mul_eq_zero.mp zero).resolve_left (show (2:ℤ)^a ≠ 0 by positivity)
  have zm := congrArg (fun t : ℤ => (t : ZMod 2)) yz
  simp only [Int.cast_sum,Int.cast_zero] at zm
  have sr : (∑ j ∈ S, (y j : ZMod 2)) = 1 := by
    rw [sum_congr rfl residues]
    simp [ha]
  rw [sr] at zm
  exact one_ne_zero zm

#print axioms signed_tail_nonzero
#print axioms uniform_saving

#print axioms window_identity
#print axioms product_bound

end Antihydra.MahlerOrbit.UniformLag
