import proofs.Antihydra.MahlerSharpBounds

namespace Antihydra.MahlerOptimal

open MahlerSharp
open private polynomials plusPoly minusPoly from proofs.Antihydra.MahlerSharpBounds
open private err3 from proofs.Antihydra.MahlerQuadraticBounds

noncomputable def scale : ℝ := 2*Real.pi/3
noncomputable def c : ℝ := Real.cos (2*Real.pi/5)
noncomputable def s : ℝ := Real.sin (2*Real.pi/5)
noncomputable def penalty : ℝ := 2*(1-c)
noncomputable def slope : ℝ := (1+2*c)/3

theorem golden : slope=(1+Real.sqrt 5)/6 := by
  unfold slope c
  rw [show 2*Real.pi/5 = 2*(Real.pi/5) by ring,Real.cos_two_mul,Real.cos_pi_div_five]
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private theorem cs_bounds : 0.309 ≤ c ∧ c ≤ 0.30903 ∧ 0.9510 ≤ s ∧ s ≤ 0.9511 := by
  have sl : (2.236:ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  have sr : Real.sqrt 5 ≤ 2.23612 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have g := golden
  unfold slope at g
  have cl : 0.309 ≤ c := by linarith only [g,sl]
  have cr : c ≤ 0.30903 := by linarith only [g,sr]
  have sp : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have sc := Real.sin_sq_add_cos_sq (2*Real.pi/5)
  change s^2+c^2=1 at sc
  have cL := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.309) cl 2
  have cR := pow_le_pow_left₀ (by linarith : 0≤c) cr 2
  refine ⟨cl,cr,?_,?_⟩
  · by_contra! h
    nlinarith only [sc,cR,pow_le_pow_left₀ sp h.le 2]
  · by_contra! h
    nlinarith only [sc,cL,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.9511) h.le 2]

private theorem scale_bounds : 2.0943 ≤ scale ∧ scale ≤ 2.0945 := by
  unfold scale
  constructor <;> linarith [Real.pi_gt_d4, Real.pi_lt_d4]

private noncomputable def tilt (e : Bool) : ℝ :=
  scale*(3*s/5 + (if e then -(39/10) else 39/10)*c)

noncomputable def potential (e : Bool) (u : ℝ) : ℝ :=
  (if e then c+13/10*s-1 else 0) + tilt e*(u-2/5) +
  (if e then -9 else -(11/2))*(u-2/5)^2

private theorem tilt_bounds :
    3.716 ≤ tilt false ∧ tilt false ≤ 3.723 ∧ -1.332 ≤ tilt true ∧ tilt true ≤ -1.326 := by
  obtain ⟨cl,cu,sl,su⟩ := cs_bounds
  obtain ⟨al,au⟩ := scale_bounds
  have sp : 0 ≤ scale := by linarith
  have pl : (1.775 : ℝ) ≤ 3*s/5+39/10*c := by linarith
  have pu : 3*s/5+39/10*c ≤ 1.777 := by linarith
  have ml : (0.6334 : ℝ) ≤ 39/10*c-3*s/5 := by linarith
  have mu : 39/10*c-3*s/5 ≤ 0.6357 := by linarith
  have l := mul_le_mul al pl (by norm_num) sp
  have u := mul_le_mul au pu (by linarith) (by norm_num)
  have lm := mul_le_mul al ml (by norm_num) sp
  have um := mul_le_mul au mu (by linarith) (by norm_num)
  unfold tilt
  simp only [if_false,if_true,Bool.false_eq_true]
  constructor
  · nlinarith only [l]
  constructor
  · nlinarith only [u]
  constructor <;> nlinarith only [lm,um]

private theorem sine_tangent {z : ℝ} (h : |z| ≤ 1) : |Real.sin z-z| ≤ z^2/6 := by
  have pos (x : ℝ) (l : 0 ≤ x) (u : x ≤ 1) : |Real.sin x-x| ≤ x^2/6 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.sin_le l))]
    nlinarith only [err3 x l,mul_nonneg (sq_nonneg x) (sub_nonneg.mpr u)]
  rcases le_or_gt 0 z with hz|hz
  · exact pos _ hz (abs_le.mp h).2
  · have p := pos (-z) (by linarith) (by linarith [(abs_le.mp h).1])
    rw [Real.sin_neg,show -Real.sin z- -z= -(Real.sin z-z) by ring,abs_neg] at p
    simpa using p

private theorem mixed (e : Bool) {v : ℝ} (lo : 1/3 ≤ v) (hi : v ≤ 1) :
    (if e then 1-penalty else 1)+potential (!e) (1-v)-potential e (2*v/3) ≤ projected e v := by
  let z := scale*(v-3/5)
  obtain ⟨a0,a1⟩ := scale_bounds
  have sp : 0 ≤ scale := by linarith
  have da : |v-3/5| ≤ 2/5 := abs_le.mpr ⟨by linarith,by linarith⟩
  have za : |z| ≤ 1 := by
    dsimp [z]
    rw [abs_mul,abs_of_nonneg sp]
    linarith only [mul_le_mul a1 da (abs_nonneg _) (by norm_num)]
  have z2 : z^2 ≤ (9/2)*(v-3/5)^2 := by
    have u : scale^2 ≤ 9/2 := by nlinarith only [pow_le_pow_left₀ sp a1 2]
    simpa [z,mul_pow] using mul_le_mul_of_nonneg_right u (sq_nonneg (v-3/5))
  have zc := Real.one_sub_sq_div_two_le_cos (x:=z)
  have za0 := sub_nonneg.mpr (Real.cos_le_one z)
  have zs := sine_tangent za
  have pro (x k : ℝ) (h : |x| ≤ k) : -k*z^2/6 ≤ x*(Real.sin z-z) := by
    have p := mul_le_mul h zs (abs_nonneg _) (le_trans (abs_nonneg _) h)
    rw [←abs_mul] at p
    linarith only [(abs_le.mp p).1]
  have id : 2*Real.pi/3*v = 2*Real.pi/5 + z := by dsimp [z,scale]; ring
  obtain ⟨cl,cu,sl,su⟩ := cs_bounds
  have cL : (c+13/10*s)*(1-Real.cos z) ≤ z^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (by linarith : c+13/10*s ≤ 2) za0,zc]
  have cR : (c-13/10*s)*(1-Real.cos z) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) za0
  have st0 := pro (-s+13/10*c) 1 (abs_le.mpr ⟨by linarith,by linarith⟩)
  have st1 := pro (-s-13/10*c) 2 (abs_le.mpr ⟨by linarith,by linarith⟩)
  have act : scale*(v-3/5)=z := rfl
  have h0 : 0 ≤ -(c+13/10*s)*(1-Real.cos z) +
      (-s+13/10*c)*(Real.sin z-z)+59/9*(v-3/5)^2 := by
    nlinarith only [cL,st0,z2,sq_nonneg (v-3/5)]
  have h1 : 0 ≤ -(c-13/10*s)*(1-Real.cos z) +
      (-s-13/10*c)*(Real.sin z-z)+3/2*(v-3/5)^2 := by
    nlinarith only [cR,st1,z2]
  unfold projected
  dsimp only
  rw [id,Real.sin_add,Real.cos_add]
  change _ ≤ c*Real.cos z-s*Real.sin z+(if e then -(13/10) else 13/10)*(s*Real.cos z+c*Real.sin z)
  cases e <;> unfold potential tilt penalty <;> simp only [Bool.not_false,Bool.not_true,if_true,if_false,Bool.false_eq_true] <;>
    dsimp [z] at h0 h1 ⊢ <;> linarith only [h0,h1]



private theorem equalPiece00 {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 2/3) :
    0 ≤ plusPoly v-1-8.123*v/3+55*v^2/18-v/100 := by
  let x := v-(0:ℝ)
  let y := (2/3:ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have ident : plusPoly v-1-8.123*v/3+55*v^2/18-v/100 = v*(1490081832*y^10 +
      184629306555*x^1*y^9 +
      1333413189225*x^2*y^8 +
      4269594841992*x^3*y^7 +
      7772999993928*x^4*y^6 +
      8755297173846*x^5*y^5 +
      6227575784946*x^6*y^4 +
      2722757144400*x^7*y^3 +
      666344290392*x^8*y^2 +
      69609623319*x^9*y^1 +
      64182493*x^10)/5120000000 := by
    dsimp [plusPoly,x,y]
    ring
  rw [ident]
  positivity

private theorem equalPiece10 {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 1/3) :
    0 ≤ minusPoly v-1+1.3819-5.874*v/3+5*v^2-1/500 := by
  let x := v-(0:ℝ)
  let y := (1/3:ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have ident : minusPoly v-1+1.3819-5.874*v/3+5*v^2-1/500 = (814817151000*y^10 +
      7226866632429*x^1*y^9 +
      28559179059606*x^2*y^8 +
      66127824641772*x^3*y^7 +
      99188798782833*x^4*y^6 +
      100510168055409*x^5*y^5 +
      69523685848116*x^6*y^4 +
      32330476677726*x^7*y^3 +
      9646745363163*x^8*y^2 +
      1663788224811*x^9*y^1 +
      125898022953*x^10)/10000000 := by
    dsimp [minusPoly,x,y]
    ring
  rw [ident]
  positivity

private theorem equalPiece11 {v : ℝ} (lo : 1/3 ≤ v) (hi : v ≤ 2/3) :
    0 ≤ minusPoly v-1+1.3819-5.874*v/3+5*v^2-1/500 := by
  let x := v-(1/3:ℝ)
  let y := (2/3:ℝ)-v
  have x0 : 0 ≤ x := sub_nonneg.mpr lo
  have y0 : 0 ≤ y := sub_nonneg.mpr hi
  have ident : minusPoly v-1+1.3819-5.874*v/3+5*v^2-1/500 = (125898022953*y^10 +
      854172234249*x^1*y^9 +
      2360201448105*x^2*y^8 +
      3294046794978*x^3*y^7 +
      2284163083296*x^4*y^6 +
      800539764039*x^5*y^5 +
      1004912145351*x^6*y^4 +
      1934466338772*x^7*y^3 +
      1691008957782*x^8*y^2 +
      695261173419*x^9*y^1 +
      112302643494*x^10)/10000000 := by
    dsimp [minusPoly,x,y]
    ring
  rw [ident]
  positivity


theorem equal_slack (e : Bool) {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 2/3) :
    (if e then 1/500 else v/100)+(if e then 1-penalty else 1)+potential e v-potential e (2*v/3) ≤ projected e v := by
  have b := polynomials lo
  obtain ⟨_,up,_,um⟩ := tilt_bounds
  have p : 1.3819 ≤ penalty := by unfold penalty; linarith only [cs_bounds.2.1]
  cases e
  · have a := equalPiece00 lo hi
    have h := mul_le_mul_of_nonneg_right up lo
    unfold potential
    simp only [Bool.false_eq_true,if_false]
    nlinarith only [a,h,b.1]
  · have a : 0 ≤ minusPoly v-1+1.3819-5.874*v/3+5*v^2-1/500 := by
      rcases le_total v (1/3) with h|h
      · exact equalPiece10 lo h
      · exact equalPiece11 h hi
    have h := mul_le_mul_of_nonneg_right um lo
    unfold potential
    simp only [if_true]
    nlinarith only [a,h,b.2,p]

theorem optimal_calibration {v : ℝ} (e d : Bool)
    (lo : (if e=d then (0:ℝ) else 1/3) ≤ v)
    (hi : v ≤ (if e=d then (2/3:ℝ) else 1)) :
    (if e then 1-penalty else 1)+potential d (if e=d then v else 1-v) -
      potential e (2*v/3) ≤ projected e v := by
  cases e <;> cases d <;> simp only [Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,not_false_eq_true] at lo hi ⊢
  · have h := equal_slack false lo hi
    simp only [Bool.false_eq_true,if_false] at h
    linarith
  · exact mixed false lo hi
  · exact mixed true lo hi
  · have h := equal_slack true lo hi
    simp only [if_true] at h
    linarith

/-- No direction and local potential can give a larger intercept at density one third. -/
theorem upper_limit (b C m : ℝ) (p : Bool → ℝ → ℝ)
    (h : ∀ (e d : Bool) (v : ℝ),
      (if e=d then (0:ℝ) else 1/3) ≤ v →
      v ≤ (if e=d then (2/3:ℝ) else 1) →
      (if e then C-m else C) + p d (if e=d then v else 1-v) - p e (2*v/3) ≤
        Real.cos (scale*v) + (if e then -b else b)*Real.sin (scale*v)) :
    C-m/3 ≤ slope := by
  have h0 := h false false 0 (by norm_num) (by norm_num)
  have h1 := h false true (3/5) (by norm_num) (by norm_num)
  have h2 := h true false (3/5) (by norm_num) (by norm_num)
  norm_num at h0
  have eq : scale*(3/5)=2*Real.pi/5 := by unfold scale; ring
  norm_num [eq] at h1 h2
  unfold slope c
  linarith only [h0,h1,h2]

#print axioms optimal_calibration
#print axioms upper_limit

end Antihydra.MahlerOptimal
