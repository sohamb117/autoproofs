import proofs.Antihydra.MahlerQuadraticBounds

namespace Antihydra.MahlerSwitch

open private from_zero err5 err7 from proofs.Antihydra.MahlerQuadraticBounds

private theorem cos_eighth (x : ℝ) (hx : 0 ≤ x) :
    Real.cos x ≤ 1-x^2/2+x^4/24-x^6/720+x^8/40320 := by
  apply sub_nonneg.mp
  apply from_zero (F := fun x => 1-x^2/2+x^4/24-x^6/720+x^8/40320-Real.cos x)
    (G := fun x => Real.sin x-(x-x^3/6+x^5/120-x^7/5040))
  · norm_num
  · intro x
    have h2 := ((hasDerivAt_id x).pow 2).div_const 2
    have h4 := ((hasDerivAt_id x).pow 4).div_const 24
    have h6 := ((hasDerivAt_id x).pow 6).div_const 720
    have h8 := ((hasDerivAt_id x).pow 8).div_const 40320
    convert ((((((hasDerivAt_const x (1 : ℝ)).sub h2).add h4).sub h6).add h8).sub
      (Real.hasDerivAt_cos x)) using 1; simp; ring
  · exact err7
  · exact hx

noncomputable def branchCost (e : Bool) (v : ℝ) : ℝ :=
  let x := 2*Real.pi/3*v
  1-Real.cos x + (if e then -(3/4) else 3/4)*(x-Real.sin x)

noncomputable def correction (e : Bool) (u : ℝ) : ℝ :=
  if e then 3.50-7.84*u+3.75*u^2 else 3.64*u^2

private noncomputable def plusPoly (v : ℝ) : ℝ :=
  (21932*v^2+11483*v^3-8018*v^4-2519*v^5+1172*v^6-92*v^8)/10000
private noncomputable def minusPoly (v : ℝ) : ℝ :=
  (21932*v^2-11484*v^3-8018*v^4+2518*v^5+1172*v^6-264*v^7-92*v^8)/10000

private theorem poly_lower {v : ℝ} (hv : 0 ≤ v) :
    plusPoly v ≤ branchCost false v ∧ minusPoly v ≤ branchCost true v := by
  let a := 2*Real.pi/3
  have al : 2*(3.14159 : ℝ)/3 ≤ a := by dsimp [a]; linarith [Real.pi_gt_d6]
  have ar : a ≤ 2*(3.14160 : ℝ)/3 := by dsimp [a]; linarith [Real.pi_lt_d6]
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have hpL (j : ℕ) := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2*3.14159/3) al j
  have hpR (j : ℕ) := pow_le_pow_left₀ a0 ar j
  have c := cos_eighth (a*v) (mul_nonneg a0 hv)
  have s := err7 (a*v) (mul_nonneg a0 hv)
  have u := err5 (a*v) (mul_nonneg a0 hv)
  have a2 : 0 ≤ (10000*(a^2/2)-(21932))*v^2 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 2
    norm_num at h
    linarith only [h]
  have p3 : 0 ≤ (10000*(a^3/8)-(11483))*v^3 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 3
    norm_num at h
    linarith only [h]
  have a4 : 0 ≤ (10000*(-a^4/24)-(-8018))*v^4 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 4
    norm_num at h
    linarith only [h]
  have p5 : 0 ≤ (10000*(-a^5/160)-(-2519))*v^5 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 5
    norm_num at h
    linarith only [h]
  have a6 : 0 ≤ (10000*(a^6/720)-(1172))*v^6 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 6
    norm_num at h
    linarith only [h]
  have a8 : 0 ≤ (10000*(-a^8/40320)-(-92))*v^8 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 8
    norm_num at h
    linarith only [h]
  have m3 : 0 ≤ (10000*(-a^3/8)-(-11484))*v^3 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 3
    norm_num at h
    linarith only [h]
  have m5 : 0 ≤ (10000*(a^5/160)-(2518))*v^5 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 5
    norm_num at h
    linarith only [h]
  have m7 : 0 ≤ (10000*(-a^7/6720)-(-264))*v^7 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 7
    norm_num at h
    linarith only [h]
  change plusPoly v ≤ 1-Real.cos (a*v)+3/4*(a*v-Real.sin (a*v)) ∧
    minusPoly v ≤ 1-Real.cos (a*v)+(-(3/4))*(a*v-Real.sin (a*v))
  unfold plusPoly minusPoly
  constructor
  · nlinarith only [c,u,a2,p3,a4,p5,a6,a8]
  · nlinarith only [c,s,a2,m3,a4,m5,a6,m7,a8]

private theorem algebra00 {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 2/3) :
    0 + correction false v - correction false (2*v/3) ≤ plusPoly v := by
  have lo' : 0 ≤ v-(0 : ℝ) := sub_nonneg.mpr lo
  have hi' : 0 ≤ (2/3 : ℝ)-v := sub_nonneg.mpr hi
  have v0 : 0 ≤ v := by linarith
  let x := v-(0 : ℝ)
  let y := (2/3 : ℝ)-v
  have x0 : 0 ≤ x := lo'
  have y0 : 0 ≤ y := hi'
  have ident : plusPoly v - (0 + correction false v - correction false (2*v/3)) =
      v^2*(623214*y^6 +
      6529653*x^1*y^5 +
      22001139*x^2*y^4 +
      34900254*x^3*y^3 +
      28726632*x^4*y^2 +
      11848077*x^5*y^1 +
      1924055*x^6)/320000 := by
    dsimp [plusPoly,correction,x,y]
    ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

private theorem algebra01 {v : ℝ} (lo : 1/3 ≤ v) (hi : v ≤ 1) :
    51/100 + correction true (1-v) - correction false (2*v/3) ≤ plusPoly v := by
  have lo' : 0 ≤ v-(1/3 : ℝ) := sub_nonneg.mpr lo
  have hi' : 0 ≤ (1 : ℝ)-v := sub_nonneg.mpr hi
  have v0 : 0 ≤ v := by linarith
  let x := v-(1/3 : ℝ)
  let y := (1 : ℝ)-v
  have x0 : 0 ≤ x := lo'
  have y0 : 0 ≤ y := hi'
  have ident : plusPoly v - (51/100 + correction true (1-v) - correction false (2*v/3)) =
      (170441*y^8 +
      312546*x^1*y^7 +
      6204276*x^2*y^6 +
      39079746*x^3*y^5 +
      94640886*x^4*y^4 +
      110299158*x^5*y^3 +
      62831700*x^6*y^2 +
      14284998*x^7*y^1 +
      117369*x^8)/1280000 := by
    dsimp [plusPoly,correction,x,y]
    ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

private theorem algebra10 {v : ℝ} (lo : 1/3 ≤ v) (hi : v ≤ 1) :
    51/100 + correction false (1-v) - correction true (2*v/3) ≤ minusPoly v := by
  have lo' : 0 ≤ v-(1/3 : ℝ) := sub_nonneg.mpr lo
  have hi' : 0 ≤ (1 : ℝ)-v := sub_nonneg.mpr hi
  have v0 : 0 ≤ v := by linarith
  let x := v-(1/3 : ℝ)
  let y := (1 : ℝ)-v
  have x0 : 0 ≤ x := lo'
  have y0 : 0 ≤ y := hi'
  have ident : minusPoly v - (51/100 + correction false (1-v) - correction true (2*v/3)) =
      (125077*y^8 +
      19770279*x^1*y^7 +
      125042913*x^2*y^6 +
      333024939*x^3*y^5 +
      471943503*x^4*y^4 +
      374303349*x^5*y^3 +
      157567275*x^6*y^2 +
      27691065*x^7*y^1 +
      104976*x^8)/640000 := by
    dsimp [minusPoly,correction,x,y]
    ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

private theorem algebra11 {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 2/3) :
    0 + correction true v - correction true (2*v/3) ≤ minusPoly v := by
  have lo' : 0 ≤ v-(0 : ℝ) := sub_nonneg.mpr lo
  have hi' : 0 ≤ (2/3 : ℝ)-v := sub_nonneg.mpr hi
  have v0 : 0 ≤ v := by linarith
  let x := v-(0 : ℝ)
  let y := (2/3 : ℝ)-v
  have x0 : 0 ≤ x := lo'
  have y0 : 0 ≤ y := hi'
  have ident : minusPoly v - (0 + correction true v - correction true (2*v/3)) =
      v*(3572100*y^7 +
      25104816*x^1*y^6 +
      74917143*x^2*y^5 +
      122712246*x^3*y^4 +
      118818360*x^4*y^3 +
      67815990*x^5*y^2 +
      21061197*x^6*y^1 +
      2735012*x^7)/80000 := by
    dsimp [minusPoly,correction,x,y]
    ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

theorem calibrated {v : ℝ} (e d : Bool)
    (lo : (if e=d then (0:ℝ) else 1/3) ≤ v)
    (hi : v ≤ (if e=d then (2/3:ℝ) else 1)) :
    (if e=d then 0 else 51/100) + correction d (if e=d then v else 1-v) -
      correction e (2*v/3) ≤ branchCost e v := by
  have v0 : 0 ≤ v := by split at lo <;> linarith
  have b := poly_lower v0
  cases e <;> cases d <;> simp only [Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,not_false_eq_true] at lo hi ⊢
  · exact (algebra00 lo hi).trans b.1
  · exact (algebra01 lo hi).trans b.1
  · exact (algebra10 lo hi).trans b.2
  · exact (algebra11 lo hi).trans b.2

#print axioms calibrated

end Antihydra.MahlerSwitch
