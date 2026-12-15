import proofs.Antihydra.MahlerHyperplanes
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace Antihydra.MahlerCarries

open Finset Polynomial

/-- Rationals having a denominator dividing a power of b. -/
def Local (b : ℕ) (x : ℚ) : Prop := ∃ (n : ℕ) (a : ℤ), x*(b:ℚ)^n=a

private theorem integer_local (b : ℕ) (a : ℤ) : Local b a := ⟨0,a,by simp⟩

private theorem local_add {b : ℕ} {x y : ℚ} (hx : Local b x) (hy : Local b y) :
    Local b (x+y) := by
  obtain ⟨n,a,ha⟩ := hx
  obtain ⟨m,c,hc⟩ := hy
  refine ⟨n+m,a*(b:ℤ)^m+c*(b:ℤ)^n,?_⟩
  push_cast
  rw [←ha,←hc,pow_add]
  ring

private theorem local_mul {b : ℕ} {x y : ℚ} (hx : Local b x) (hy : Local b y) :
    Local b (x*y) := by
  obtain ⟨n,a,ha⟩ := hx
  obtain ⟨m,c,hc⟩ := hy
  refine ⟨n+m,a*c,?_⟩
  push_cast
  rw [←ha,←hc,pow_add]
  ring

private theorem local_neg {b : ℕ} {x : ℚ} (hx : Local b x) :
    Local b (-x) := by
  obtain ⟨n,a,ha⟩ := hx
  exact ⟨n,-a,by push_cast; linarith⟩

private theorem local_pow {b : ℕ} {x : ℚ} (hx : Local b x) (n : ℕ) :
    Local b (x^n) := by
  induction n with
  | zero => simpa using integer_local b 1
  | succ n ih => rw [pow_succ]; exact local_mul ih hx

/-- Integer polynomials preserve this localization. -/
theorem eval_local {b : ℕ} {x : ℚ} (hx : Local b x) (P : ℤ[X]) :
    Local b (P.eval₂ (Int.castRingHom ℚ) x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [Polynomial.eval₂_add]; exact local_add hp hq
  | monomial n z =>
    rw [Polynomial.eval₂_monomial]
    exact local_mul (integer_local b z) (local_pow hx n)

theorem dyadic_triadic_integer {x : ℚ} (h₂ : Local 2 x) (h₃ : Local 3 x) :
    ∃ z : ℤ, x=z := by
  obtain ⟨m,a,ha⟩ := h₂
  obtain ⟨n,b,hb⟩ := h₃
  norm_num at ha hb
  have cross : a*(3:ℤ)^n=b*(2:ℤ)^m := by
    exact_mod_cast (show (a:ℚ)*3^n=(b:ℚ)*2^m by rw [←ha,←hb]; ring)
  have dvd : (2:ℤ)^m ∣ a*(3:ℤ)^n := ⟨b,by rw [cross]; ring⟩
  have absD := Int.natAbs_dvd_natAbs.mpr dvd
  simp only [Int.natAbs_pow,Int.natAbs_mul] at absD
  change 2^m ∣ a.natAbs*3^n at absD
  have absA := (((by decide : Nat.Coprime 2 3).pow_left m).pow_right n).dvd_of_dvd_mul_right absD
  have d : (2:ℤ)^m ∣ a := Int.natAbs_dvd_natAbs.mp (by simpa [Int.natAbs_pow] using absA)
  obtain ⟨t,ht⟩ := d
  refine ⟨t,?_⟩
  rw [ht,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at ha
  exact (mul_right_cancel₀ (by positivity : (2:ℚ)^m≠0)) (by linarith only [ha] : x*2^m=(t:ℚ)*2^m)

def q : ℚ := 2/3

/-- The prefix below degree R becomes dyadic after multiplying by q^(-R). -/
private theorem low_dyadic (R : ℕ) (coeff : ℕ → ℤ) :
    Local 2 (-(∑ n ∈ range R, (coeff n:ℚ)*q^n)/q^R) := by
  refine ⟨R,-∑ n ∈ range R, coeff n*(2:ℤ)^n*3^(R-n),?_⟩
  have scale : (2:ℚ)^R/q^R = 3^R := by unfold q; rw [div_pow]; field_simp
  push_cast
  change -(∑ n ∈ range R, (coeff n:ℚ)*q^n)/q^R*2^R = _
  rw [show -(∑ n ∈ range R, (coeff n:ℚ)*q^n)/q^R*2^R =
      -(∑ n ∈ range R, (coeff n:ℚ)*q^n)*(2^R/q^R) by ring,scale,neg_mul,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have h := Finset.mem_range.mp hn
  rw [show R=n+(R-n) by omega] at ⊢
  simp only [pow_add,Nat.add_sub_cancel_left]
  unfold q
  rw [div_pow]
  field_simp
  ring

/-- Integral carry after splitting the evaluated polynomial into its terms
    below degree R and the shifted remaining polynomial. The seed enters
    through (a-τ) = q^R z. All operations take place in the rationals. -/
theorem integer_carry (R : ℕ) (coeff : ℕ → ℤ) (a : ℚ) (τ z : ℤ) (P high : ℤ[X])
    (seed : a-τ=q^R*(z:ℚ))
    (split : (a-τ)*P.eval₂ (Int.castRingHom ℚ) a =
      (∑ n ∈ range R, (coeff n:ℚ)*q^n)+q^R*high.eval₂ (Int.castRingHom ℚ) q) :
    ∃ t : ℤ, -(∑ n ∈ range R, (coeff n:ℚ)*q^n)/q^R = t := by
  apply dyadic_triadic_integer (low_dyadic R coeff)
  have hq : Local 3 q := ⟨1,2,by norm_num [q]⟩
  have ha : Local 3 a := by
    rw [show a = (τ:ℚ)+q^R*(z:ℚ) by linarith only [seed]]
    exact local_add (integer_local _ _) (local_mul (local_pow hq _) (integer_local _ _))
  have rewrite : -(∑ n ∈ range R, (coeff n:ℚ)*q^n)/q^R =
      high.eval₂ (Int.castRingHom ℚ) q - (z:ℚ)*P.eval₂ (Int.castRingHom ℚ) a := by
    apply (div_eq_iff (pow_ne_zero _ (by norm_num [q] : q≠0))).mpr
    rw [seed] at split
    linarith only [split]
  rw [rewrite,sub_eq_add_neg]
  exact local_add (eval_local hq _) (local_neg (local_mul (integer_local _ _) (eval_local ha _)))

private theorem split_polynomial (H : ℤ[X]) (R : ℕ) :
    ∃ high : ℤ[X], H.eval₂ (Int.castRingHom ℚ) q =
      (∑ n ∈ range R, (H.coeff n:ℚ)*q^n)+q^R*high.eval₂ (Int.castRingHom ℚ) q := by
  let v := H.natDegree+1
  refine ⟨∑ j ∈ range v, C (H.coeff (R+j))*X^j,?_⟩
  rw [Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℚ) (show H.natDegree < R+v by dsimp [v]; omega),
    sum_range_add]
  simp only [eval₂_finset_sum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,
    Finset.mul_sum,pow_add]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

/-- The polynomial split in the carry lemma exists for every integer
    polynomial evaluated on a finite orbit prefix. -/
theorem carry_of_evaluated_polynomial (R : ℕ) (A P : ℤ[X]) (τ z : ℤ)
    (seed : A.eval₂ (Int.castRingHom ℚ) q-τ=q^R*z) :
    let H := (A-C τ)*(P.comp A)
    ∃ t : ℤ, -(∑ n ∈ range R, (H.coeff n:ℚ)*q^n)/q^R = t := by
  let H := (A-C τ)*(P.comp A)
  obtain ⟨high,s⟩ := split_polynomial H R
  apply integer_carry R H.coeff (A.eval₂ (Int.castRingHom ℚ) q) τ z P high seed
  simpa only [H,Polynomial.eval₂_mul,Polynomial.eval₂_sub,Polynomial.eval₂_C,Polynomial.eval₂_comp] using s

noncomputable def digitPolynomial (b : ℕ → ℕ) (R : ℕ) : ℤ[X] :=
  1+∑ n ∈ range R, C (b n:ℤ)*X^n

private theorem eval_succ (b : ℕ → ℕ) (R : ℕ) :
    (digitPolynomial b (R+1)).eval₂ (Int.castRingHom ℚ) q =
      (digitPolynomial b R).eval₂ (Int.castRingHom ℚ) q+(b R:ℚ)*q^R := by
  simp [digitPolynomial,sum_range_succ,add_assoc]

open private shift_step from proofs.Antihydra.Proof

/-- The finite prefix identities giving the signed seed heights as carry inputs. -/
theorem even_seed (R : ℕ) :
    (digitPolynomial OrbitWindow.digit R).eval₂ (Int.castRingHom ℚ) q-(-20) =
      q^R*(3*((height R 8-1:ℕ):ℚ)) := by
  induction R with
  | zero => norm_num [digitPolynomial,height]
  | succ R ih =>
    have step : 2*((height (R+1) 8-1:ℕ):ℚ)=3*((height R 8-1:ℕ):ℚ)+(OrbitWindow.digit R:ℚ) := by
      exact_mod_cast shift_step R
    rw [eval_succ,pow_succ]
    unfold q at ih ⊢
    linarith only [ih,congrArg (fun z : ℚ => (2/3:ℚ)^R*z) step]

theorem odd_seed (R : ℕ) :
    (digitPolynomial MahlerOrbit.p R).eval₂ (Int.castRingHom ℚ) q-25 =
      q^R*(-3*(height R 8:ℚ)) := by
  induction R with
  | zero => norm_num [digitPolynomial,height]
  | succ R ih =>
    have step : 2*(height (R+1) 8:ℚ)+(MahlerOrbit.p R:ℚ)=3*(height R 8:ℚ) := by
      exact_mod_cast (show 2*height (R+1) 8+MahlerOrbit.p R=3*height R 8 by
        rw [height]; unfold MahlerOrbit.p; omega)
    rw [eval_succ,pow_succ]
    unfold q at ih ⊢
    linarith only [ih,congrArg (fun z : ℚ => (2/3:ℚ)^R*z) step]

open private height_floor from proofs.Antihydra.Proof
open private scale from proofs.Antihydra.MahlerMatching

/-- Every dyadic window starting at s≥8 contains each parity. This gives a
    digit in the middle portion of every long sumset gap in the carry proof. -/
theorem dyadic_has_parity {s b : ℕ} (hs : 8 ≤ s) (hb : b < 2) :
    ∃ t : ℕ, s ≤ t ∧ t < 2*s ∧ MahlerOrbit.p t=b := by
  by_contra! missing
  let k := s-1
  have ends : ∀ t < k, MahlerOrbit.p (s+t) = MahlerOrbit.p (s+1+t) := by
    intro t ht
    have n := missing (s+t) (by omega) (by dsimp [k] at ht; omega)
    have m := missing (s+1+t) (by omega) (by dsimp [k] at ht; omega)
    unfold MahlerOrbit.p at *
    omega
  have co := ((by decide : Nat.Coprime 2 3).pow_left k).pow_right k
  have hd : 2^k ∣ MahlerMatching.gap s (s+1) :=
    co.dvd_of_dvd_mul_left ⟨_,(scale (by omega : s ≤ s+1) k ends).symm⟩
  have lower := (height_floor s).1
  have pos : 0 < MahlerMatching.gap s (s+1) := by
    change 0 < 3*height s 8/2-height s 8; omega
  have gapHi : 2*MahlerMatching.gap s (s+1) ≤ height s 8 := by
    change 2*(3*height s 8/2-height s 8) ≤ height s 8; omega
  have e : 2^s ≤ height s 8 := by
    calc 2^s = 2*2^k := by rw [show s=k+1 by dsimp [k]; omega,pow_succ]; ring
         _ ≤ 2*MahlerMatching.gap s (s+1) := Nat.mul_le_mul_left _ (Nat.le_of_dvd pos hd)
         _ ≤ _ := gapHi
  have compare : 4^s ≤ 3^s*8 := by
    calc 4^s = 2^s*2^s := by rw [←mul_pow]; norm_num
         _ ≤ 2^s*height s 8 := Nat.mul_le_mul_left _ e
         _ ≤ _ := (height_floor s).2
  have reverse : 3^s*8 < 4^s := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [pow_add,pow_add]
    have x := Nat.pow_le_pow_left (by decide : 3 ≤ 4) u
    have y : 0 < 3^u := by positivity
    norm_num
    omega
  omega

#print axioms dyadic_has_parity
#print axioms integer_carry
#print axioms carry_of_evaluated_polynomial
#print axioms even_seed
#print axioms odd_seed

end Antihydra.MahlerCarries
