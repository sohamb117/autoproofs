import proofs.Antihydra.GenerationDrift
import proofs.Antihydra.OrbitWindow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Antihydra.TrueCofactor

open GenerationDrift MahlerQuarter
open private height_floor from proofs.Antihydra.Proof

def y (s : ℕ) := height s 8-1

private theorem cast_y (s : ℕ) : (y s:ℝ)=(height s 8:ℝ)-1 := by
  unfold y
  rw [Nat.cast_sub (by have h := (height_floor s).1; omega)]
  norm_num

theorem positive (s : ℕ) : 0<y s := by
  unfold y
  have h := (height_floor s).1
  omega

theorem lower (s : ℕ) : 7*(3/2:ℝ)^s ≤ (y s:ℝ) := by
  have n := (OrbitWindow.scaled_bounds s).1
  change 7*3^s≤2^s*y s at n
  have r : (7:ℝ)*3^s≤2^s*(y s:ℝ) := by exact_mod_cast n
  rw [div_pow,mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

private theorem upper (s : ℕ) : y s≤2^(s+3) := by
  have cap (t : ℕ) : height t 8≤2^(t+3) := by
    induction t with
    | zero => decide
    | succ t ih =>
      change 3*height t 8/2≤_
      rw [show t+1+3=(t+3)+1 by omega,pow_succ]
      omega
  unfold y
  have := cap s
  omega

noncomputable def quotient (s d : ℕ) : ℝ := (y (s+d):ℝ)/((3/2:ℝ)^d*(y s:ℝ))

/-- This is a positive, exceptionally small real linear form after ANY
genuine intervening even height. No logarithm lower bound is used. -/
theorem near (s d : ℕ) (hit : evens s<evens (s+d)) :
    0<quotient s d-1 ∧ quotient s d-1<1/(y s:ℝ) := by
  have py : (0:ℝ)<y s := by exact_mod_cast positive s
  have power : (0:ℝ)<(3/2:ℝ)^d := by positivity
  have den := mul_pos power py
  have ident := height_identity s d
  rw [←cast_y,←cast_y] at ident
  have nonzero := (half_iff s d).2 hit
  have fu := (MahlerQuarter.f_bounds s).2
  have fl := (MahlerQuarter.f_bounds (s+d)).1
  have du : drift s d<(3/2:ℝ)^d := by
    unfold drift
    linarith only [mul_lt_mul_of_pos_left fu power,fl]
  have ratio : quotient s d-1=drift s d/((3/2:ℝ)^d*(y s:ℝ)) := by
    rw [quotient,ident,sub_div,div_self den.ne']
  rw [ratio]
  constructor
  · exact div_pos (by linarith) den
  · have top := (div_lt_div_iff_of_pos_right den).2 du
    simpa [div_mul_eq_div_div, power.ne'] using top

/-- A positive rational form in the primes two and three and one cofactor ratio. -/
noncomputable def form (i j k l v u : ℕ) : ℝ :=
  ((2:ℝ)^i*3^j*v)/((2:ℝ)^k*3^l*u)

/-- The sole external hypothesis in the logarithmic separation theorem.
It is the positive-rational case of Matveev's theorem, after combining
equal bases and bounding their absolute exponents by i+j+k+l+1. -/
def LogarithmBound (C : ℝ) : Prop :=
  ∀ i j k l v u : ℕ, 0<v → 0<u → 0<form i j k l v u-1 →
    -(C*(1+Real.log (i+j+k+l+1:ℕ))*(1+Real.log (max u v:ℕ))) <
      Real.log (form i j k l v u-1)

private theorem exponents {s g a b u : ℕ} (posg : 0<g) (posu : 0<u)
    (fact : y s=g*2^a*3^b*u) : a≤s+3 ∧ b≤s+3 := by
  have ga : 2^a≤y s := by
    rw [fact]
    calc 2^a ≤ g*2^a := Nat.le_mul_of_pos_left _ posg
         _ ≤ g*2^a*3^b := Nat.le_mul_of_pos_right _ (by positivity)
         _ ≤ _ := Nat.le_mul_of_pos_right _ posu
  have gb : 2^b≤y s := by
    rw [fact]
    calc (2:ℕ)^b ≤ 3^b := Nat.pow_le_pow_left (by decide) _
         _ ≤ g*2^a*3^b := Nat.le_mul_of_pos_left _ (by positivity)
         _ ≤ _ := Nat.le_mul_of_pos_right _ posu
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (ga.trans (upper s)),
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (gb.trans (upper s))⟩

/-- Common factors cancel first, whether or not the individual odd
cofactors are small. The assertion applies to all genuine windows. -/
theorem separation {C : ℝ} (deep : LogarithmBound C) (cp : 0≤C)
    {s d g a b c e u v : ℕ} (pg : 0<g) (pu : 0<u) (pv : 0<v)
    (start : y s=g*2^a*3^b*u) (finish : y (s+d)=g*2^c*3^e*v)
    (hit : evens s<evens (s+d)) :
    s*Real.log (3/2) < C*(1+Real.log (6*(s+d)+13:ℕ))*(1+Real.log (max u v:ℕ)) := by
  have pgr : (0:ℝ)<g := by exact_mod_cast pg
  have pur : (0:ℝ)<u := by exact_mod_cast pu
  have sg := exponents pg pu start
  have tg := exponents pg pv finish
  have form_eq : quotient s d=form (d+c) e a (d+b) v u := by
    rw [quotient,start,finish,form]
    push_cast
    rw [div_pow,pow_add,pow_add]
    field_simp
    ring
  obtain ⟨pl,up⟩ := near s d hit
  have dl := deep (d+c) e a (d+b) v u pv pu (by rwa [←form_eq])
  rw [←form_eq] at dl
  have lim := Real.log_lt_log pl up
  rw [one_div,Real.log_inv] at lim
  have sd := lower s
  have powpos : (0:ℝ)<(3/2:ℝ)^s := by positivity
  have logy := Real.log_le_log powpos (show (3/2:ℝ)^s≤(y s:ℝ) by linarith)
  rw [Real.log_pow] at logy
  have comp : d+c+e+a+(d+b)+1≤6*(s+d)+13 := by omega
  have logcomp := Real.log_le_log (show (0:ℝ)<(d+c+e+a+(d+b)+1:ℕ) by positivity) (show ((d+c+e+a+(d+b)+1:ℕ):ℝ)≤(6*(s+d)+13:ℕ) by exact_mod_cast comp)
  have coef : 0≤1+Real.log (max u v:ℕ) := by
    have m : (1:ℝ)≤(max u v:ℕ) := by exact_mod_cast (show 1≤max u v by omega)
    linarith [Real.log_nonneg m]
  linarith only [dl,lim,logy,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left logcomp 1) cp) coef]

/-- Two true endpoint cofactors of polynomial size force exponential-in-a-
square-root separation of their times. The logarithmic form is preferable
here because it retains the effective constant without rounding. -/
theorem polynomial {C : ℝ} (deep : LogarithmBound C) (cp : 0≤C)
    {s d g a b c e u v A : ℕ} (pg : 0<g) (pu : 0<u) (pv : 0<v)
    (start : y s=g*2^a*3^b*u) (finish : y (s+d)=g*2^c*3^e*v)
    (hit : evens s<evens (s+d)) (small : max u v ≤ (6*(s+d)+13)^A) :
    s*Real.log (3/2) < C*(A+1)*(1+Real.log (6*(s+d)+13:ℕ))^2 := by
  let x : ℝ := ((6*(s+d)+13:ℕ):ℝ)
  have pos : (1:ℝ)≤x := by dsimp [x]; exact_mod_cast (show 1≤6*(s+d)+13 by omega)
  have nonneg := Real.log_nonneg pos
  have lum := Real.log_le_log (show (0:ℝ)<(max u v:ℕ) by exact_mod_cast (show 0<max u v by omega))
    (show ((max u v:ℕ):ℝ)≤x^A by dsimp [x]; exact_mod_cast small)
  rw [Real.log_pow] at lum
  have scale : 1+Real.log (max u v:ℕ) ≤ (A+1)*(1+Real.log x) := by
    have az : (0:ℝ)≤A := by positivity
    linarith
  have fac : 0≤C*(1+Real.log x) := mul_nonneg cp (by linarith)
  have h := separation deep cp pg pu pv start finish hit
  change (s:ℝ)*Real.log (3/2) < C*(1+Real.log x)*(1+Real.log (max u v:ℕ)) at h
  exact h.trans_le (by change C*(1+Real.log x)*(1+Real.log (max u v:ℕ))≤C*(A+1)*(1+Real.log x)^2; nlinarith only [mul_le_mul_of_nonneg_left scale fac])

#print axioms lower
#print axioms near
#print axioms separation
#print axioms polynomial

end Antihydra.TrueCofactor
