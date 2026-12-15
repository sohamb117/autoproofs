import proofs.Antihydra.MahlerSharp

namespace Antihydra.MahlerSigned
open Real

noncomputable def A : ℝ := (3-√3)/2
noncomputable def C : ℝ := (√3-1)/2
noncomputable def D : ℝ := (13/10)*(√3/2-2/3)

private noncomputable def R (r t : ℝ) : ℝ := (-16+16*r)*t^4+(104-24*r)*t^3+(-16+80*r)*t^2+(12*r+80)*t+12+8*r
private noncomputable def S (r t : ℝ) : ℝ := (-64/3+16*r)*t^3+(224/3-80*r/3)*t^2+(-24+40*r)*t+24

private theorem positive (r t y : ℝ) (rl : 1.7≤r) (ru : r≤1.8) (ht : 0≤t) (hy : -(1/2)≤y) :
    0≤ R r t+(13/10)*y*S r t := by
  have a : 0≤ -64/3+16*r := by linarith
  have b : 0≤ 224/3-80*r/3 := by linarith
  have c : 0≤ -24+40*r := by linarith
  have hs : 0≤S r t := by unfold S; positivity
  have diff : R r t-13/20*S r t=(16*r-16)*t^4+(1768/15-172*r/5)*t^3+
      (292*r/3-968/15)*t^2+(478/5-14*r)*t+(8*r-18/5) := by unfold R S; ring
  have d : 0≤16*r-16 := by linarith
  have e : 0≤1768/15-172*r/5 := by linarith
  have f : 0≤292*r/3-968/15 := by linarith
  have g : 0≤478/5-14*r := by linarith
  have h : 0≤8*r-18/5 := by linarith
  have hr : 0≤R r t-13/20*S r t := by rw [diff]; positivity
  nlinarith only [hr,mul_nonneg (show 0≤y+1/2 by linarith) hs]

private theorem algebra (r x y : ℝ) (root : r^2=3) (rl : 1.7≤r) (ru : r≤1.8)
    (xl : r/2≤x) (xu : x≤1) (yl : -(1/2)≤y) :
    2*(2*x^2-1)-r*(4*x^3-3*x)+(13/10)*(2*(2*y*x)-r*(y*(4*x^2-1))) ≤
    (3-r)/2-(r-1)/2*(2*(4*x^3-3*x)^2-1)-(13/10)*(r/2-2/3)*(2*(y*(4*x^2-1))*(4*x^3-3*x)) := by
  let t := x-r/2
  have re : r*(4*x^3 - 3*x) - r/2 - 4*x^2 - (r/2 - 1/2)*(2*(4*x^3 - 3*x)^2 - 1) + 7/2=(1-x)*t*R r t := by
    unfold R t
    linear_combination (r^4*(1/2 - x/2) + r^3*(5*x^2 - 6*x + 1) + r^2*(-20*x^3 + 27*x^2 - 12*x + 5) + r*(40*x^4 - 56*x^3 + 39*x^2 - 21*x - 2) - 40*x^5 + 48*x^4 - 32*x^3 + 21*x^2 + 4*x - 1)*root
  have im : r*(4*x^2 - 1) - 4*x + (2/3 - r/2)*(8*x^2 - 2)*(4*x^3 - 3*x)=(1-x)*t*S r t := by
    unfold S t
    linear_combination (r^3*(x - 1) + r^2*(-8*x^2 + 10*x - 2) + r*(24*x^3 - 100*x^2/3 + 13*x - 11/3) - 32*x^4 + 40*x^3 - 16*x^2 + 8*x)*root
  have hp := positive r t y rl ru (by dsimp [t]; linarith) yl
  have q := mul_nonneg (mul_nonneg (show 0≤1-x by linarith) (show 0≤t by dsimp [t]; linarith)) hp
  nlinarith only [re,congrArg (fun v : ℝ => (13/10)*y*v) im,q]

/-- A single full-scale signed Fourier mode majorizes the transferred projection. -/
theorem majorant {z : ℝ} (lo : -(π/6)≤z) (hi : z≤π/6) :
    2*cos (2*z)-√3*cos (3*z)+(13/10)*(2*sin (2*z)-√3*sin (3*z)) ≤
      A-C*cos (6*z)-D*sin (6*z) := by
  let x := cos z
  let y := sin z
  have root : (√3:ℝ)^2=3 := Real.sq_sqrt (by norm_num)
  have b := Real.sqrt_nonneg (3:ℝ)
  have xl : √3/2≤x := by
    have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z)
      (show π/6≤π by linarith [Real.pi_pos]) (abs_le.mpr ⟨lo,hi⟩)
    simpa [Real.cos_pi_div_six,Real.cos_abs,x] using h
  have yl : -(1/2:ℝ)≤y := by
    have h := sin_le_sin_of_le_of_le_pi_div_two (show -(π/2)≤ -(π/6) by linarith [Real.pi_pos])
      (show z≤π/2 by linarith [Real.pi_pos]) lo
    simpa [Real.sin_neg,Real.sin_pi_div_six,y] using h
  have s3 : sin (3*z)=y*(4*x^2-1) := by
    dsimp [y,x]
    rw [Real.sin_three_mul]
    linear_combination -4*sin z * Real.sin_sq_add_cos_sq z
  rw [show 6*z=2*(3*z) by ring,Real.cos_two_mul (3*z),Real.sin_two_mul (3*z),
    Real.cos_two_mul z,Real.sin_two_mul z,Real.cos_three_mul z,s3]
  exact algebra (√3) x y root (by nlinarith) (by nlinarith) xl (Real.cos_le_one z) yl

#print axioms majorant
end Antihydra.MahlerSigned
