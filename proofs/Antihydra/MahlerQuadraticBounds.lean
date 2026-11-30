import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Antihydra.MahlerQuadratic

private theorem from_zero {F G : ℝ → ℝ} (h0 : F 0 = 0)
    (hder : ∀ x, HasDerivAt F (G x) x) (hn : ∀ x, 0 ≤ x → 0 ≤ G x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ F x := by
  have m := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (fun x _ => (hder x).continuousAt.continuousWithinAt)
    (fun x _ => (hder x).differentiableAt.differentiableWithinAt)
    (fun x hi => by rw [(hder x).deriv]; exact hn x (interior_subset hi))
  simpa [h0] using m (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx

private theorem err3 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.sin x - (x - x^3/6) := by
  apply from_zero (F := fun x => Real.sin x - (x - x^3/6)) (G := fun x => Real.cos x - (1 - x^2/2))
  · norm_num
  · intro x
    convert ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6))) using 1; simp; ring
  · intro y _; linarith [Real.one_sub_sq_div_two_le_cos (x := y)]
  · exact hx

private theorem err4 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (1 - x^2/2 + x^4/24) - Real.cos x := by
  apply from_zero (F := fun x => (1 - x^2/2 + x^4/24) - Real.cos x) (G := fun x => Real.sin x - (x - x^3/6))
  · norm_num
  · intro x
    convert ((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (Real.hasDerivAt_cos x)) using 1; simp; ring
  · exact err3
  · exact hx

private theorem err5 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (x - x^3/6 + x^5/120) - Real.sin x := by
  apply from_zero (F := fun x => (x - x^3/6 + x^5/120) - Real.sin x) (G := fun x => (1 - x^2/2 + x^4/24) - Real.cos x)
  · norm_num
  · intro x
    convert ((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (Real.hasDerivAt_sin x)) using 1; simp; ring
  · exact err4
  · exact hx

private theorem err6 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720) := by
  apply from_zero (F := fun x => Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720)) (G := fun x => (x - x^3/6 + x^5/120) - Real.sin x)
  · norm_num
  · intro x
    convert ((Real.hasDerivAt_cos x).sub ((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (((hasDerivAt_id x).pow 6).div_const 720))) using 1; simp; ring
  · exact err5
  · exact hx

private theorem err7 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.sin x - (x - x^3/6 + x^5/120 - x^7/5040) := by
  apply from_zero (F := fun x => Real.sin x - (x - x^3/6 + x^5/120 - x^7/5040)) (G := fun x => Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720))
  · norm_num
  · intro x
    convert ((Real.hasDerivAt_sin x).sub ((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (((hasDerivAt_id x).pow 7).div_const 5040))) using 1; simp; ring
  · exact err6
  · exact hx


private def plusPos {R : Type*} [Semiring R] (x : R) : R :=
  707*1024^6 + 3067*1024^5*x + 8017*1024^3*x^3 + 2518*1024^2*x^4

private def plusNeg {R : Type*} [Semiring R] (x : R) : R :=
  11484*1024^4*x^2 + 1173*1024*x^5 + 264*x^6

private def minusPos {R : Type*} [Semiring R] (x : R) : R :=
  14800*1024^6 + 3067*1024^4*x^2 + 11483*1024^3*x^3 + 8017*1024^2*x^4

private def minusNeg {R : Type*} [Semiring R] (x : R) : R :=
  30708*1024^5*x + 2519*1024*x^5 + 1173*x^6

set_option maxRecDepth 10000 in
private theorem cell_check : ∀ i : Fin 1025,
    plusNeg (i.val+1) ≤ plusPos i.val ∧ minusNeg (i.val+1) ≤ minusPos i.val := by
  decide +kernel

private theorem grid {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    plusNeg (1024*t) ≤ plusPos (1024*t) ∧ minusNeg (1024*t) ≤ minusPos (1024*t) := by
  let i := ⌊1024*t⌋₊
  have il : (i : ℝ) ≤ 1024*t := Nat.floor_le (by positivity)
  have ir : 1024*t ≤ (i : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have bi : i < 1025 := by
    have : (i : ℝ) < 1025 := by linarith
    exact_mod_cast this
  have c := cell_check ⟨i,bi⟩
  change plusNeg (i+1) ≤ plusPos i ∧ minusNeg (i+1) ≤ minusPos i at c
  have cr : plusNeg ((i : ℝ)+1) ≤ plusPos (i : ℝ) ∧
      minusNeg ((i : ℝ)+1) ≤ minusPos (i : ℝ) := by
    unfold plusPos plusNeg minusPos minusNeg at c ⊢
    exact_mod_cast c
  have h0 : 0 ≤ 1024*t := by positivity
  constructor
  · calc plusNeg (1024*t) ≤ plusNeg ((i : ℝ)+1) := by unfold plusNeg; gcongr
         _ ≤ plusPos (i : ℝ) := cr.1
         _ ≤ _ := by unfold plusPos; gcongr
  · calc minusNeg (1024*t) ≤ minusNeg ((i : ℝ)+1) := by unfold minusNeg; gcongr
         _ ≤ minusPos (i : ℝ) := cr.2
         _ ≤ _ := by unfold minusPos; gcongr


/-- A certified lower bound on each of the two branches of the harmonic. -/
theorem lower_branches {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    1 + 3*t/2 - 5*t^2/2 ≤ Real.cos (2*Real.pi/3*t) + 3/4*Real.sin (2*Real.pi/3*t) ∧
    1 + 3*t/2 - 5*t^2/2 - 37/25 ≤ Real.cos (2*Real.pi/3*t) - 3/4*Real.sin (2*Real.pi/3*t) := by
  let a := 2*Real.pi/3
  have al : 2*(3.14159 : ℝ)/3 ≤ a := by dsimp [a]; linarith [Real.pi_gt_d6]
  have ar : a ≤ 2*(3.14160 : ℝ)/3 := by dsimp [a]; linarith [Real.pi_lt_d6]
  have al0 : 0 ≤ a := by dsimp [a]; positivity
  have hpL (j : ℕ) := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2*3.14159/3) al j
  have hpR (j : ℕ) := pow_le_pow_left₀ al0 ar j
  have c := err6 (a*t) (mul_nonneg al0 lo)
  have s := err7 (a*t) (mul_nonneg al0 lo)
  have u := err5 (a*t) (mul_nonneg al0 lo)
  obtain ⟨gp,gm⟩ := grid lo hi
  unfold plusPos plusNeg at gp
  unfold minusPos minusNeg at gm
  have gpt := mul_nonneg (sub_nonneg.mpr gp) lo
  change 1 + 3*t/2 - 5*t^2/2 ≤ Real.cos (a*t) + 3/4*Real.sin (a*t) ∧
    1 + 3*t/2 - 5*t^2/2 - 37/25 ≤ Real.cos (a*t) - 3/4*Real.sin (a*t)
  have p1 : 0 ≤ (10000*(3*a/4-3/2) - (707))*t^1 := by
    apply mul_nonneg _ (pow_nonneg lo _)
    have h := hpL 1
    norm_num at h
    linarith only [h]
  have a2 : 0 ≤ (10000*(5/2-a^2/2) - (3067))*t^2 := by
    apply mul_nonneg _ (pow_nonneg lo _)
    have h := hpR 2
    norm_num at h
    linarith only [h]
  have p3 : 0 ≤ (10000*(-a^3/8) - (-11484))*t^3 := by
    apply mul_nonneg _ (pow_nonneg lo _)
    have h := hpR 3
    norm_num at h
    linarith only [h]
  have a4 : 0 ≤ (10000*(a^4/24) - (8017))*t^4 := by
    apply mul_nonneg _ (pow_nonneg lo _)
    have h := hpL 4
    norm_num at h
    linarith only [h]
  have p5 : 0 ≤ (10000*(a^5/160) - (2518))*t^5 := by
    apply mul_nonneg _ (pow_nonneg lo _)
    have h := hpL 5
    norm_num at h
    linarith only [h]
  have a6 : 0 ≤ (10000*(-a^6/720) - (-1173))*t^6 := by
    apply mul_nonneg _ (pow_nonneg lo _)
    have h := hpR 6
    norm_num at h
    linarith only [h]
  have p7 : 0 ≤ (10000*(-a^7/6720) - (-264))*t^7 := by
    apply mul_nonneg _ (pow_nonneg lo _)
    have h := hpR 7
    norm_num at h
    linarith only [h]
  have m1 : 0 ≤ (10000*(-3*a/4-3/2) - (-30708))*t^1 := by
    apply mul_nonneg _ (pow_nonneg lo _)
    have h := hpR 1
    norm_num at h
    linarith only [h]
  have m3 : 0 ≤ (10000*(a^3/8) - (11483))*t^3 := by
    apply mul_nonneg _ (pow_nonneg lo _)
    have h := hpL 3
    norm_num at h
    linarith only [h]
  have m5 : 0 ≤ (10000*(-a^5/160) - (-2519))*t^5 := by
    apply mul_nonneg _ (pow_nonneg lo _)
    have h := hpR 5
    norm_num at h
    linarith only [h]
  constructor
  · nlinarith only [c,s,gpt,p1,a2,p3,a4,p5,a6,p7]
  · nlinarith only [c,u,gm,m1,a2,m3,a4,m5,a6]

private theorem half_angle {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 2*Real.pi/3) :
    x/2*(1+Real.cos x) ≤ Real.sin x := by
  have h : x/2 < Real.pi/2 := by linarith [Real.pi_pos]
  have co := Real.cos_pos_of_mem_Ioo (show x/2 ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2)
    from ⟨by linarith [Real.pi_pos],h⟩)
  have t := Real.le_tan (x := x/2) (by linarith) h
  rw [Real.tan_eq_sin_div_cos,le_div_iff₀ co] at t
  have sc := Real.sin_two_mul (x/2)
  have cc := Real.cos_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at sc cc
  rw [cc,sc]
  nlinarith only [mul_le_mul_of_nonneg_right t co.le]

/-- Loss on the two signs of the normalized harmonic, including its linear term. -/
theorem upper_branches {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 2*Real.pi/3) :
    Real.cos x + 3/4*Real.sin x ≤ 1 + 3/4*x - (1-Real.pi/4)*(1-Real.cos x) ∧
    Real.cos x - 3/4*Real.sin x ≤ 1 - 3/4*x - (1-Real.pi/4)*(1-Real.cos x) := by
  have c := sub_nonneg.mpr (Real.cos_le_one x)
  have s := Real.sin_le lo
  have h := half_angle lo hi
  have ht := mul_le_mul_of_nonneg_right (by linarith : x/2 ≤ Real.pi/3) c
  have g := mul_nonneg Real.pi_pos.le c
  constructor <;> nlinarith only [h,ht,s,g]

theorem loss_nonneg (x : ℝ) : 0 ≤ (1-Real.pi/4)*(1-Real.cos x) :=
  mul_nonneg (by linarith [Real.pi_lt_d2]) (sub_nonneg.mpr (Real.cos_le_one _))

theorem switch_loss {x : ℝ} (lo : Real.pi/6 ≤ x) (hi : x ≤ 2*Real.pi/3) :
    1/40 ≤ (1-Real.pi/4)*(1-Real.cos x) := by
  have c := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi/6)
    (by linarith [Real.pi_pos] : x ≤ Real.pi) lo
  have sq := Real.sq_cos_pi_div_six
  have cs : 1/8 ≤ 1-Real.cos x := by nlinarith [sq_nonneg (Real.cos (Real.pi/6)-7/8)]
  have p : (1/5 : ℝ) ≤ 1-Real.pi/4 := by linarith [Real.pi_lt_d2]
  linarith only [mul_le_mul p cs (by norm_num : (0:ℝ) ≤ 1/8) (by linarith : 0 ≤ 1-Real.pi/4)]

end Antihydra.MahlerQuadratic
