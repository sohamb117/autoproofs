import proofs.Antihydra.MahlerSwitchBounds

namespace Antihydra.MahlerSharp

open private from_zero err7 from proofs.Antihydra.MahlerQuadraticBounds
open private cos_eighth from proofs.Antihydra.MahlerSwitchBounds

private theorem err9 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - Real.sin x := by
  apply from_zero (F := fun x => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - Real.sin x) (G := fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - Real.cos x)
  · norm_num
  · intro x
    convert ((((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (((hasDerivAt_id x).pow 7).div_const 5040)).add (((hasDerivAt_id x).pow 9).div_const 362880)).sub (Real.hasDerivAt_sin x)) using 1; simp; ring
  · exact fun y hy => sub_nonneg.mpr (cos_eighth y hy)
  · exact hx

private theorem err10 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800) := by
  apply from_zero (F := fun x => Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800)) (G := fun x => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - Real.sin x)
  · norm_num
  · intro x
    convert ((Real.hasDerivAt_cos x).sub ((((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (((hasDerivAt_id x).pow 6).div_const 720)).add (((hasDerivAt_id x).pow 8).div_const 40320)).sub (((hasDerivAt_id x).pow 10).div_const 3628800))) using 1; simp; ring
  · exact err9
  · exact hx

private theorem err11 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800) := by
  apply from_zero (F := fun x => Real.sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800)) (G := fun x => Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800))
  · norm_num
  · intro x
    convert ((Real.hasDerivAt_sin x).sub ((((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (((hasDerivAt_id x).pow 7).div_const 5040)).add (((hasDerivAt_id x).pow 9).div_const 362880)).sub (((hasDerivAt_id x).pow 11).div_const 39916800))) using 1; simp; ring
  · exact err10
  · exact hx

noncomputable def projected (e : Bool) (v : ℝ) : ℝ :=
  let x := 2*Real.pi/3*v
  Real.cos x + (if e then -(13/10) else 13/10)*Real.sin x

noncomputable def potential (e : Bool) (u : ℝ) : ℝ :=
  if e then 1.1043+10.4423*u-14.7320*u^2 else 8.1666*u-5.5462*u^2

private noncomputable def plusPoly (v : ℝ) : ℝ :=
  (10000000+27227136*v^1-21932455*v^2-19905265*v^3+8017209*v^4+4365712*v^5-1172248*v^6-455957*v^7+91822*v^8+27778*v^9-4476*v^10-1108*v^11)/10000000

private noncomputable def minusPoly (v : ℝ) : ℝ :=
  (10000000-27227137*v^1-21932455*v^2+19905264*v^3+8017209*v^4-4365713*v^5-1172248*v^6+455956*v^7+91822*v^8-27779*v^9-4476*v^10)/10000000

private theorem polynomials {v : ℝ} (hv : 0 ≤ v) :
    plusPoly v ≤ projected false v ∧ minusPoly v ≤ projected true v := by
  let a := 2*Real.pi/3
  have al : 2*(3.141592653 : ℝ)/3 ≤ a := by dsimp [a]; linarith [Real.pi_gt_d20]
  have ar : a ≤ 2*(3.141592654 : ℝ)/3 := by dsimp [a]; linarith [Real.pi_lt_d20]
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have hpL (j : ℕ) := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2*3.141592653/3) al j
  have hpR (j : ℕ) := pow_le_pow_left₀ a0 ar j
  have c := err10 (a*v) (mul_nonneg a0 hv)
  have s := err11 (a*v) (mul_nonneg a0 hv)
  have u := err9 (a*v) (mul_nonneg a0 hv)
  have p1 : 0 ≤ (10000000*((13 : ℝ)*a^1/10)-(27227136))*v^1 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 1
    norm_num at h
    linarith only [h]
  have c2 : 0 ≤ (10000000*((-1 : ℝ)*a^2/2)-(-21932455))*v^2 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 2
    norm_num at h
    linarith only [h]
  have p3 : 0 ≤ (10000000*((-13 : ℝ)*a^3/60)-(-19905265))*v^3 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 3
    norm_num at h
    linarith only [h]
  have c4 : 0 ≤ (10000000*((1 : ℝ)*a^4/24)-(8017209))*v^4 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 4
    norm_num at h
    linarith only [h]
  have p5 : 0 ≤ (10000000*((13 : ℝ)*a^5/1200)-(4365712))*v^5 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 5
    norm_num at h
    linarith only [h]
  have c6 : 0 ≤ (10000000*((-1 : ℝ)*a^6/720)-(-1172248))*v^6 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 6
    norm_num at h
    linarith only [h]
  have p7 : 0 ≤ (10000000*((-13 : ℝ)*a^7/50400)-(-455957))*v^7 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 7
    norm_num at h
    linarith only [h]
  have c8 : 0 ≤ (10000000*((1 : ℝ)*a^8/40320)-(91822))*v^8 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 8
    norm_num at h
    linarith only [h]
  have p9 : 0 ≤ (10000000*((13 : ℝ)*a^9/3628800)-(27778))*v^9 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 9
    norm_num at h
    linarith only [h]
  have c10 : 0 ≤ (10000000*((-1 : ℝ)*a^10/3628800)-(-4476))*v^10 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 10
    norm_num at h
    linarith only [h]
  have p11 : 0 ≤ (10000000*((-13 : ℝ)*a^11/399168000)-(-1108))*v^11 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 11
    norm_num at h
    linarith only [h]
  have m1 : 0 ≤ (10000000*((-13 : ℝ)*a^1/10)-(-27227137))*v^1 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 1
    norm_num at h
    linarith only [h]
  have m3 : 0 ≤ (10000000*((13 : ℝ)*a^3/60)-(19905264))*v^3 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 3
    norm_num at h
    linarith only [h]
  have m5 : 0 ≤ (10000000*((-13 : ℝ)*a^5/1200)-(-4365713))*v^5 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 5
    norm_num at h
    linarith only [h]
  have m7 : 0 ≤ (10000000*((13 : ℝ)*a^7/50400)-(455956))*v^7 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpL 7
    norm_num at h
    linarith only [h]
  have m9 : 0 ≤ (10000000*((-13 : ℝ)*a^9/3628800)-(-27779))*v^9 := by
    apply mul_nonneg _ (pow_nonneg hv _)
    have h := hpR 9
    norm_num at h
    linarith only [h]
  change plusPoly v ≤ Real.cos (a*v)+13/10*Real.sin (a*v) ∧
    minusPoly v ≤ Real.cos (a*v)+(-(13/10))*Real.sin (a*v)
  unfold plusPoly minusPoly
  constructor
  · nlinarith only [c,s,p1,c2,p3,c4,p5,c6,p7,c8,p9,c10,p11]
  · nlinarith only [c,u,m1,c2,m3,c4,m5,c6,m7,c8,m9,c10]

private theorem piece000 {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 2/3) :
    1 + potential false v - potential false (2*v/3) ≤ plusPoly v := by
  let x := v-(0 : ℝ)
  let y := (2/3 : ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have v0 : 0 ≤ v := by linarith
  have ident : plusPoly v - (1 + potential false v - potential false (2*v/3)) =
      v*(151637832*y^10 +
      176296836555*x^1*y^9 +
      1318650939225*x^2*y^8 +
      4290852481992*x^3*y^7 +
      7916292233928*x^4*y^6 +
      9054557505846*x^5*y^5 +
      6583050764946*x^6*y^4 +
      2986509344400*x^7*y^3 +
      787985230392*x^8*y^2 +
      101692913319*x^9*y^1 +
      3777708493*x^10)/5120000000 := by
    dsimp [plusPoly,potential,x,y]
    ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

private theorem algebra00 {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 2/3) :
    1 + potential false v - potential false (2*v/3) ≤ plusPoly v := by
  exact piece000 (by linarith) hi

private theorem piece010 {v : ℝ} (lo : 1/3 ≤ v) (hi : v ≤ 3/5) :
    1 + potential true (1-v) - potential false (2*v/3) ≤ plusPoly v := by
  let x := v-(1/3 : ℝ)
  let y := (3/5 : ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have ident : plusPoly v - (1 + potential true (1-v) - potential false (2*v/3)) =
      (13500195425341796875*y^11 +
      121631297399560546875*x^1*y^10 +
      487263814068251953125*x^2*y^9 +
      1139276503931839453125*x^3*y^8 +
      1713546337745017968750*x^4*y^7 +
      1719763925748864468750*x^5*y^6 +
      1152349307458631606250*x^6*y^5 +
      497786780167596326250*x^7*y^4 +
      126358029274930500375*x^8*y^3 +
      14718249686834591175*x^9*y^2 +
      170714327884332705*x^10*y^1 +
      11641364200949697*x^11)/10485760000000 := by
    dsimp [plusPoly,potential,x,y]
    ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

private theorem piece011 {v : ℝ} (lo : 3/5 ≤ v) (hi : v ≤ 1) :
    1 + potential true (1-v) - potential false (2*v/3) ≤ plusPoly v := by
  let x := v-(3/5 : ℝ)
  let y := (1 : ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have ident : plusPoly v - (1 + potential true (1-v) - potential false (2*v/3)) =
      (591442574859*y^11 +
      3254891210670*x^1*y^10 +
      1560534138281350*x^2*y^9 +
      14055064095792375*x^3*y^8 +
      56491536642221250*x^4*y^7 +
      132571468927875000*x^5*y^6 +
      200108999442375000*x^6*y^5 +
      201461242034531250*x^7*y^4 +
      135272299810546875*x^8*y^3 +
      58413170144531250*x^9*y^2 +
      14719217285156250*x^10*y^1 +
      1648978662109375*x^11)/46080000000 := by
    dsimp [plusPoly,potential,x,y]
    ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

private theorem algebra01 {v : ℝ} (lo : 1/3 ≤ v) (hi : v ≤ 1) :
    1 + potential true (1-v) - potential false (2*v/3) ≤ plusPoly v := by
  by_cases h0 : v ≤ 3/5
  · exact piece010 (by linarith) h0
  exact piece011 (by linarith) hi

private theorem piece100 {v : ℝ} (lo : 1/3 ≤ v) (hi : v ≤ 3/5) :
    1-1383/1000 + potential false (1-v) - potential true (2*v/3) ≤ minusPoly v := by
  let x := v-(1/3 : ℝ)
  let y := (3/5 : ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have ident : minusPoly v - (1-1383/1000 + potential false (1-v) - potential true (2*v/3)) =
      (180510224150390625*y^10 +
      1706982403371093750*x^1*y^9 +
      6891840510753515625*x^2*y^8 +
      15618948906425625000*x^3*y^7 +
      21838855689886781250*x^4*y^6 +
      19382789675364862500*x^5*y^5 +
      10738141195377476250*x^6*y^4 +
      3456375225727617000*x^7*y^3 +
      540138873806272125*x^8*y^2 +
      27244798749485910*x^9*y^1 +
      2854510970822109*x^10)/10485760000000 := by
    dsimp [minusPoly,potential,x,y]
    ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

private theorem piece101 {v : ℝ} (lo : 3/5 ≤ v) (hi : v ≤ 1) :
    1-1383/1000 + potential false (1-v) - potential true (2*v/3) ≤ minusPoly v := by
  let x := v-(3/5 : ℝ)
  let y := (1 : ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have ident : minusPoly v - (1-1383/1000 + potential false (1-v) - potential true (2*v/3)) =
      (435072545469*y^10 +
      4648007338260*x^1*y^9 +
      167448821644975*x^2*y^8 +
      1340965009418000*x^3*y^7 +
      4980501808071250*x^4*y^6 +
      10619756533475000*x^5*y^5 +
      14098272347968750*x^6*y^4 +
      11910755566250000*x^7*y^3 +
      6252111487890625*x^8*y^2 +
      1864626757812500*x^9*y^1 +
      241982294921875*x^10)/92160000000 := by
    dsimp [minusPoly,potential,x,y]
    ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

private theorem algebra10 {v : ℝ} (lo : 1/3 ≤ v) (hi : v ≤ 1) :
    1-1383/1000 + potential false (1-v) - potential true (2*v/3) ≤ minusPoly v := by
  by_cases h0 : v ≤ 3/5
  · exact piece100 (by linarith) h0
  exact piece101 (by linarith) hi

private theorem piece110 {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 1/3) :
    1-1383/1000 + potential true v - potential true (2*v/3) ≤ minusPoly v := by
  let x := v-(0 : ℝ)
  let y := (1/3 : ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have ident : minusPoly v - (1-1383/1000 + potential true v - potential true (2*v/3)) =
      (816647670000*y^10 +
      6945445659429*x^1*y^9 +
      26152948347606*x^2*y^8 +
      57228796253772*x^3*y^7 +
      80246289280833*x^4*y^6 +
      74906120705409*x^5*y^5 +
      46767796300116*x^6*y^4 +
      19073299665726*x^7*y^3 +
      4789056050163*x^8*y^2 +
      656009147811*x^9*y^1 +
      36933778953*x^10)/10000000 := by
    dsimp [minusPoly,potential,x,y]
    ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

private theorem piece111 {v : ℝ} (lo : 1/3 ≤ v) (hi : v ≤ 5/12) :
    1-1383/1000 + potential true v - potential true (2*v/3) ≤ minusPoly v := by
  let x := v-(1/3 : ℝ)
  let y := (5/12 : ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have ident : minusPoly v - (1-1383/1000 + potential true v - potential true (2*v/3)) =
      (9681968549855232*y^10 +
      78032391362248704*x^1*y^9 +
      275564883489472512*x^2*y^8 +
      557413964209741824*x^3*y^7 +
      707588074167865344*x^4*y^6 +
      579243092557867776*x^5*y^5 +
      301209169934022912*x^6*y^4 +
      93427317384110208*x^7*y^3 +
      14990760605206404*x^8*y^2 +
      998712697800231*x^9*y^1 +
      80621465345220*x^10)/2500000 := by
    dsimp [minusPoly,potential,x,y]
    ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

private theorem piece112 {v : ℝ} (lo : 5/12 ≤ v) (hi : v ≤ 1/2) :
    1-1383/1000 + potential true v - potential true (2*v/3) ≤ minusPoly v := by
  let x := v-(5/12 : ℝ)
  let y := (1/2 : ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have ident : minusPoly v - (1-1383/1000 + potential true v - potential true (2*v/3)) =
      (80621465345220*y^10 +
      613716609104169*x^1*y^9 +
      11525795806941846*x^2*y^8 +
      80006830547370192*x^3*y^7 +
      271945104977781216*x^4*y^6 +
      539959735296207072*x^5*y^5 +
      674453251620101952*x^6*y^4 +
      540445630018832640*x^7*y^3 +
      270925149517152768*x^8*y^2 +
      77639686639186176*x^9*y^1 +
      9735675723376128*x^10)/2500000 := by
    dsimp [minusPoly,potential,x,y]
    ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

private theorem piece113 {v : ℝ} (lo : 1/2 ≤ v) (hi : v ≤ 2/3) :
    1-1383/1000 + potential true v - potential true (2*v/3) ≤ minusPoly v := by
  let x := v-(1/2 : ℝ)
  let y := (2/3 : ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have ident : minusPoly v - (1-1383/1000 + potential true v - potential true (2*v/3)) =
      (19014991647219*y^10 +
      267169723482249*x^1*y^9 +
      1629113647499784*x^2*y^8 +
      5699847099691440*x^3*y^7 +
      12732738975248400*x^4*y^6 +
      19058381925718896*x^5*y^5 +
      19427755540850784*x^6*y^4 +
      13357240461785088*x^7*y^3 +
      5941965151972224*x^8*y^2 +
      1547357192027904*x^9*y^1 +
      179408095484928*x^10)/5000000 := by
    dsimp [minusPoly,potential,x,y]
    ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

private theorem algebra11 {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 2/3) :
    1-1383/1000 + potential true v - potential true (2*v/3) ≤ minusPoly v := by
  by_cases h0 : v ≤ 1/3
  · exact piece110 (by linarith) h0
  by_cases h1 : v ≤ 5/12
  · exact piece111 (by linarith) h1
  by_cases h2 : v ≤ 1/2
  · exact piece112 (by linarith) h2
  exact piece113 (by linarith) hi

theorem calibrated {v : ℝ} (e d : Bool)
    (lo : (if e=d then (0:ℝ) else 1/3) ≤ v)
    (hi : v ≤ (if e=d then (2/3:ℝ) else 1)) :
    (if e then 1-1383/1000 else 1) + potential d (if e=d then v else 1-v) -
      potential e (2*v/3) ≤ projected e v := by
  have v0 : 0 ≤ v := by split at lo <;> linarith
  have b := polynomials v0
  cases e <;> cases d <;> simp only [Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,not_false_eq_true] at lo hi ⊢
  · exact (algebra00 lo hi).trans b.1
  · exact (algebra01 lo hi).trans b.1
  · exact (algebra10 lo hi).trans b.2
  · exact (algebra11 lo hi).trans b.2

#print axioms calibrated

end Antihydra.MahlerSharp
