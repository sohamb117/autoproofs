import proofs.Antihydra.MahlerSharpBounds

namespace Antihydra.MahlerOptimalUpper

open private cos_eighth from proofs.Antihydra.MahlerSwitchBounds
open private err9 err11 from proofs.Antihydra.MahlerSharpBounds

noncomputable def localLoss (e : Bool) (v : ℝ) : ℝ :=
  let x := 2*Real.pi/3*v
  1-Real.cos x + (if e then -(13/10) else 13/10)*(x-Real.sin x)

noncomputable def correction (e : Bool) (u : ℝ) : ℝ :=
  if e then 3.3137-5.6602*u+1.731*u^2 else -0.1144*u+4.8776*u^2

private noncomputable def plusPoly (v : ℝ) : ℝ :=
  (21932*v^2+19905*v^3-8018*v^4-4366*v^5+1172*v^6+455*v^7-92*v^8-28*v^9)/10000

private noncomputable def minusPoly (v : ℝ) : ℝ :=
  (21932*v^2-19906*v^3-8018*v^4+4365*v^5+1172*v^6-456*v^7-92*v^8+27*v^9-2*v^11)/10000

private theorem polynomials {v : ℝ} (hv : 0 ≤ v) :
    plusPoly v ≤ localLoss false v ∧ minusPoly v ≤ localLoss true v := by
  let a := 2*Real.pi/3
  have al : 2*(3.14159 : ℝ)/3 ≤ a := by dsimp [a]; linarith [Real.pi_gt_d6]
  have ar : a ≤ 2*(3.14160 : ℝ)/3 := by dsimp [a]; linarith [Real.pi_lt_d6]
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have hpL (j : ℕ) := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2*3.14159/3) al j
  have hpR (j : ℕ) := pow_le_pow_left₀ a0 ar j
  have c := cos_eighth (a*v) (mul_nonneg a0 hv)
  have u := err9 (a*v) (mul_nonneg a0 hv)
  have l := err11 (a*v) (mul_nonneg a0 hv)
  have c2 : 0 ≤ (10000*((1:ℝ)*a^2/2)-(21932))*v^2 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 2
    norm_num at h
    linarith only [h]
  have p3 : 0 ≤ (10000*((13:ℝ)*a^3/60)-(19905))*v^3 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 3
    norm_num at h
    linarith only [h]
  have c4 : 0 ≤ (10000*((-1:ℝ)*a^4/24)-(-8018))*v^4 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 4
    norm_num at h
    linarith only [h]
  have p5 : 0 ≤ (10000*((-13:ℝ)*a^5/1200)-(-4366))*v^5 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 5
    norm_num at h
    linarith only [h]
  have c6 : 0 ≤ (10000*((1:ℝ)*a^6/720)-(1172))*v^6 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 6
    norm_num at h
    linarith only [h]
  have p7 : 0 ≤ (10000*((13:ℝ)*a^7/50400)-(455))*v^7 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 7
    norm_num at h
    linarith only [h]
  have c8 : 0 ≤ (10000*((-1:ℝ)*a^8/40320)-(-92))*v^8 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 8
    norm_num at h
    linarith only [h]
  have p9 : 0 ≤ (10000*((-13:ℝ)*a^9/3628800)-(-28))*v^9 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 9
    norm_num at h
    linarith only [h]
  have m3 : 0 ≤ (10000*((-13:ℝ)*a^3/60)-(-19906))*v^3 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 3
    norm_num at h
    linarith only [h]
  have m5 : 0 ≤ (10000*((13:ℝ)*a^5/1200)-(4365))*v^5 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 5
    norm_num at h
    linarith only [h]
  have m7 : 0 ≤ (10000*((-13:ℝ)*a^7/50400)-(-456))*v^7 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 7
    norm_num at h
    linarith only [h]
  have m9 : 0 ≤ (10000*((13:ℝ)*a^9/3628800)-(27))*v^9 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 9
    norm_num at h
    linarith only [h]
  have m11 : 0 ≤ (10000*((-13:ℝ)*a^11/399168000)-(-2))*v^11 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 11
    norm_num at h
    linarith only [h]
  change plusPoly v ≤ 1-Real.cos (a*v)+13/10*(a*v-Real.sin (a*v)) ∧
    minusPoly v ≤ 1-Real.cos (a*v)+(-(13/10))*(a*v-Real.sin (a*v))
  unfold plusPoly minusPoly
  constructor
  · nlinarith only [c,u,c2,p3,c4,p5,c6,p7,c8,p9]
  · nlinarith only [c,l,c2,m3,c4,m5,c6,m7,c8,m9,m11]

private theorem piece000 {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 1/6) :
    0 + correction false v - correction false (2*v/3) ≤ plusPoly v := by
  let x := v-(0:ℝ)
  let y := (1/6:ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have v0 : 0 ≤ v := by linarith
  have id : plusPoly v - (0 + correction false v - correction false (2*v/3)) = v*(160123392*y^8 +
      919465344*x^1*y^7 +
      2184974352*x^2*y^6 +
      2752396848*x^3*y^5 +
      1958603976*x^4*y^4 +
      795620664*x^5*y^3 +
      209912679*x^6*y^2 +
      59970732*x^7*y^1 +
      13839182*x^8)/2500 := by
    dsimp [plusPoly,correction,x,y]
    ring
  rw [←sub_nonneg,id]
  positivity

private theorem piece001 {v : ℝ} (lo : 1/6 ≤ v) (hi : v ≤ 1/3) :
    0 + correction false v - correction false (2*v/3) ≤ plusPoly v := by
  let x := v-(1/6:ℝ)
  let y := (1/3:ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have v0 : 0 ≤ v := by linarith
  have id : plusPoly v - (0 + correction false v - correction false (2*v/3)) = v*(13839182*y^8 +
      161456180*x^1*y^7 +
      920310815*x^2*y^6 +
      2885743532*x^3*y^5 +
      5305236956*x^4*y^4 +
      5893841264*x^5*y^3 +
      3905960768*x^6*y^2 +
      1425012800*x^7*y^1 +
      220706048*x^8)/2500 := by
    dsimp [plusPoly,correction,x,y]
    ring
  rw [←sub_nonneg,id]
  positivity

private theorem piece002 {v : ℝ} (lo : 1/3 ≤ v) (hi : v ≤ 2/3) :
    0 + correction false v - correction false (2*v/3) ≤ plusPoly v := by
  let x := v-(1/3:ℝ)
  let y := (2/3:ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have v0 : 0 ≤ v := by linarith
  have id : plusPoly v - (0 + correction false v - correction false (2*v/3)) = v*(3448532*y^8 +
      38233118*x^1*y^7 +
      177987962*x^2*y^6 +
      455174240*x^3*y^5 +
      702668039*x^4*y^4 +
      673696508*x^5*y^3 +
      393342221*x^6*y^2 +
      128279576*x^7*y^1 +
      17936660*x^8)/10000 := by
    dsimp [plusPoly,correction,x,y]
    ring
  rw [←sub_nonneg,id]
  positivity

private theorem algebra00 {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 2/3) :
    0 + correction false v - correction false (2*v/3) ≤ plusPoly v := by
  by_cases h0 : v ≤ 1/6
  · exact piece000 (by linarith) h0
  by_cases h1 : v ≤ 1/3
  · exact piece001 (by linarith) h1
  exact piece002 (by linarith) hi

private theorem piece010 {v : ℝ} (lo : 1/3 ≤ v) (hi : v ≤ 1) :
    21/100 + correction true (1-v) - correction false (2*v/3) ≤ plusPoly v := by
  let x := v-(1/3:ℝ)
  let y := (1:ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have id : plusPoly v - (21/100 + correction true (1-v) - correction false (2*v/3)) = (349553*y^9 +
      3137961*x^1*y^8 +
      358023924*x^2*y^7 +
      2479180500*x^3*y^6 +
      7438319262*x^4*y^5 +
      12356015886*x^5*y^4 +
      12243221604*x^6*y^3 +
      7232390532*x^7*y^2 +
      2358321561*x^8*y^1 +
      327496689*x^9)/5120000 := by
    dsimp [plusPoly,correction,x,y]
    ring
  rw [←sub_nonneg,id]
  positivity

private theorem algebra01 {v : ℝ} (lo : 1/3 ≤ v) (hi : v ≤ 1) :
    21/100 + correction true (1-v) - correction false (2*v/3) ≤ plusPoly v := by
  exact piece010 (by linarith) hi

private theorem piece100 {v : ℝ} (lo : 1/3 ≤ v) (hi : v ≤ 1) :
    21/100 + correction false (1-v) - correction true (2*v/3) ≤ minusPoly v := by
  let x := v-(1/3:ℝ)
  let y := (1:ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have id : minusPoly v - (21/100 + correction false (1-v) - correction true (2*v/3)) = (3193693*y^11 +
      4567347015*x^1*y^10 +
      42142983651*x^2*y^9 +
      172966078593*x^3*y^8 +
      413628305490*x^4*y^7 +
      634819362966*x^5*y^6 +
      648300660822*x^6*y^5 +
      440498799666*x^7*y^4 +
      192029454081*x^8*y^3 +
      48748459635*x^9*y^2 +
      5498583831*x^10*y^1 +
      3129597*x^11)/20480000 := by
    dsimp [minusPoly,correction,x,y]
    ring
  rw [←sub_nonneg,id]
  positivity

private theorem algebra10 {v : ℝ} (lo : 1/3 ≤ v) (hi : v ≤ 1) :
    21/100 + correction false (1-v) - correction true (2*v/3) ≤ minusPoly v := by
  exact piece100 (by linarith) hi

private theorem piece110 {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 2/3) :
    0 + correction true v - correction true (2*v/3) ≤ minusPoly v := by
  let x := v-(0:ℝ)
  let y := (2/3:ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have v0 : 0 ≤ v := by linarith
  have id : minusPoly v - (0 + correction true v - correction true (2*v/3)) = v*(557048583*y^10 +
      5812888536*x^1*y^9 +
      26987604057*x^2*y^8 +
      73412533656*x^3*y^7 +
      129562713270*x^4*y^6 +
      154975744152*x^5*y^5 +
      127186986834*x^6*y^4 +
      70674954408*x^7*y^3 +
      25426810035*x^8*y^2 +
      5341848912*x^9*y^1 +
      496805861*x^10)/5120000 := by
    dsimp [minusPoly,correction,x,y]
    ring
  rw [←sub_nonneg,id]
  positivity

private theorem algebra11 {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 2/3) :
    0 + correction true v - correction true (2*v/3) ≤ minusPoly v := by
  exact piece110 (by linarith) hi

theorem calibrated {v : ℝ} (e d : Bool)
    (lo : (if e=d then (0:ℝ) else 1/3) ≤ v)
    (hi : v ≤ (if e=d then (2/3:ℝ) else 1)) :
    (if e=d then 0 else 21/100)+correction d (if e=d then v else 1-v) -
      correction e (2*v/3) ≤ localLoss e v := by
  have v0 : 0 ≤ v := by split at lo <;> linarith
  have p := polynomials v0
  cases e <;> cases d <;> simp only [Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,not_false_eq_true] at lo hi ⊢
  · exact (algebra00 lo hi).trans p.1
  · exact (algebra01 lo hi).trans p.1
  · exact (algebra10 lo hi).trans p.2
  · exact (algebra11 lo hi).trans p.2

#print axioms calibrated

end Antihydra.MahlerOptimalUpper
