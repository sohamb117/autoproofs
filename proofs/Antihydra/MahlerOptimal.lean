import proofs.Antihydra.MahlerOptimalBounds
import proofs.Antihydra.MahlerSharp

namespace Antihydra.MahlerOptimal

open Finset MahlerOrbit MahlerQuarter
open private bit amplitude nextAmp data phases amplitude_bounds from proofs.Antihydra.MahlerSharp
open private cs_bounds tilt tilt_bounds from proofs.Antihydra.MahlerOptimalBounds

noncomputable def seedPotential (n : ℕ) : ℝ := potential (bit n) (amplitude n)

private theorem one_step (n : ℕ) :
    1-penalty*(evenBit n:ℝ)+seedPotential (n+1)-seedPotential n ≤ MahlerSharp.harmonic (13/10) n := by
  obtain ⟨l,u,v,w⟩ := data n
  have h := optimal_calibration (bit n) (bit (n+1)) l u
  rw [v,w,←(phases n).1] at h
  unfold seedPotential
  rcases bit_cases n with e|e <;> simpa [bit,e] using h

/-- The optimal symbolic slope, instantiated at every actual seed-eight prefix. -/
theorem attained (N : ℕ) :
    N-penalty*(evens N:ℝ)+seedPotential N-seedPotential 0 ≤ MahlerSharp.total (13/10) N := by
  induction N with
  | zero => simp [evens,MahlerSharp.total]
  | succ n ih =>
    have h : MahlerSharp.total (13/10) (n+1) = MahlerSharp.total (13/10) n +
        MahlerSharp.harmonic (13/10) n := sum_range_succ _ _
    rw [h,evens_step]
    push_cast
    linarith only [ih,one_step n]

private theorem terminal (N : ℕ) : -2.37 ≤ seedPotential N := by
  obtain ⟨l,u⟩ := amplitude_bounds N
  obtain ⟨cl,_,sl,_⟩ := cs_bounds
  obtain ⟨dp,up,dm,um⟩ := tilt_bounds
  let z := amplitude N-2/5
  have zl : -(0.4:ℝ) ≤ z := by dsimp [z]; linarith
  have zu : z ≤ 0.4 := by dsimp [z]; linarith
  have z2 : z^2 ≤ 0.16 := by nlinarith only [mul_nonneg (sub_nonneg.mpr zu) (sub_nonneg.mpr zl)]
  unfold seedPotential potential
  cases b : bit N <;> simp only [b,if_true,if_false,Bool.false_eq_true]
  · have h : -1.4892 ≤ tilt false*z := by
      nlinarith only [mul_nonneg (by linarith : 0 ≤ tilt false) (sub_nonneg.mpr zl),up]
    change -2.37 ≤ 0+tilt false*z + -(11/2)*z^2
    nlinarith only [h,z2]
  · have h : -0.5328 ≤ tilt true*z := by
      nlinarith only [mul_nonneg (by linarith : 0 ≤ -tilt true) (sub_nonneg.mpr zu),dm]
    change -2.37 ≤ c+13/10*s-1+tilt true*z + -9*z^2
    nlinarith only [h,z2,cl,sl]

private theorem initial : seedPotential 0 < 0.27 := by
  obtain ⟨_,cu,_,su⟩ := cs_bounds
  obtain ⟨_,_,dm,um⟩ := tilt_bounds
  obtain ⟨fl,fu⟩ := seed_fraction_enclosure
  have b : bit 0 = true := by decide +kernel
  unfold seedPotential potential amplitude
  simp only [b,if_true]
  let z := f 0-3/5
  have zl : 0.26417 ≤ z := by dsimp [z]; linarith
  have zu : z ≤ 0.26418 := by dsimp [z]; linarith
  have p := mul_le_mul (by linarith : -tilt true ≤ 1.332) zu ((by norm_num : (0:ℝ)≤0.26417).trans zl) (by norm_num)
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.26417) zl 2
  rw [show 1-f 0-2/5 = -z by dsimp [z]; ring]
  nlinarith only [cu,su,p,sq]

theorem safe (N : ℕ) (h : MahlerSharp.total (13/10) N ≤ slope*N-2.64) : N ≤ 3*evens N := by
  by_contra! neg
  have nr : 3*(evens N:ℝ)<N := by exact_mod_cast neg
  have pp : 0 < penalty := by unfold penalty; linarith only [cs_bounds.2.1]
  have g := mul_pos pp (by linarith only [nr] : 0 < (N:ℝ)/3-(evens N:ℝ))
  have sl : slope = 1-penalty/3 := by unfold slope penalty; ring
  rw [sl] at h
  nlinarith only [attained N,terminal N,initial,h,g]

theorem first_failure (N : ℕ) (bad : N = 3*evens N+1) :
    slope*N-2.18 < MahlerSharp.total (13/10) N := by
  have nr : (N:ℝ)=3*(evens N:ℝ)+1 := by exact_mod_cast bad
  have g := congrArg (fun z:ℝ => penalty*z) nr
  change penalty*(N:ℝ) = penalty*(3*(evens N:ℝ)+1) at g
  have pl : 1.3819 ≤ penalty := by unfold penalty; linarith only [cs_bounds.2.1]
  have sl : slope = 1-penalty/3 := by unfold slope penalty; ring
  rw [sl]
  nlinarith only [attained N,terminal N,initial,g,pl]

#print axioms attained
#print axioms safe
#print axioms first_failure

end Antihydra.MahlerOptimal
