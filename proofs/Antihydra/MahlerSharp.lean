import proofs.Antihydra.MahlerSharpBounds
import proofs.Antihydra.MahlerFourierLoss

namespace Antihydra.MahlerSharp

open Finset MahlerOrbit MahlerQuarter
open private bit_real from proofs.Antihydra.MahlerQuarter

private def bit (n : ℕ) : Bool := decide (evenBit n = 1)
private noncomputable def amplitude (n : ℕ) : ℝ := if bit n then 1-f n else f n
private noncomputable def nextAmp (n : ℕ) : ℝ := if bit n then 1-f (n+1) else f (n+1)

private theorem data (n : ℕ) :
    (if bit n = bit (n+1) then (0:ℝ) else 1/3) ≤ nextAmp n ∧
    nextAmp n ≤ (if bit n = bit (n+1) then (2/3:ℝ) else 1) ∧
    (if bit n=bit (n+1) then nextAmp n else 1-nextAmp n) = amplitude (n+1) ∧
    2*nextAmp n/3 = amplitude n := by
  have d := bit_real n
  have d' := bit_real (n+1)
  obtain ⟨fl,fu⟩ := f_bounds (n+1)
  obtain ⟨gl,gu⟩ := f_bounds ((n+1)+1)
  rcases bit_cases n with e|e <;> rcases bit_cases (n+1) with k|k <;>
    simp [bit,amplitude,nextAmp,e,k] at d d' ⊢ <;> exact ⟨by norm_num; linarith,by linarith,by linarith⟩

private theorem amplitude_bounds (n : ℕ) : 0 ≤ amplitude n ∧ amplitude n ≤ 2/3 := by
  have d := bit_real n
  obtain ⟨l,u⟩ := f_bounds (n+1)
  rcases bit_cases n with e|e <;> simp [bit,amplitude,e] at d ⊢ <;> constructor <;> linarith

noncomputable def harmonic (b : ℝ) (n : ℕ) : ℝ :=
  Real.cos (2*Real.pi*half n)+b*Real.sin (2*Real.pi*half n)
noncomputable def total (b : ℝ) (N : ℕ) : ℝ := ∑ n ∈ range N, harmonic b n

private theorem phases (n : ℕ) :
    harmonic (13/10) n = projected (bit n) (nextAmp n) ∧
    1+3*Real.pi/2*(f (n+1)-f n)-MahlerQuadratic.harmonic n =
      MahlerSwitch.branchCost (bit n) (nextAmp n) := by
  have d := bit_real n
  have h := half_digits n
  rcases bit_cases n with e|e
  · simp [e] at d h
    unfold harmonic projected MahlerSwitch.branchCost MahlerQuadratic.harmonic
    simp [bit,nextAmp,e]
    rw [show half n = f (n+1)/3 by linarith,show 2*Real.pi*(f (n+1)/3) = 2*Real.pi/3*f (n+1) by ring,
      show f n=2*f (n+1)/3 by linarith]
    constructor <;> ring
  · simp [e] at d h
    unfold harmonic projected MahlerSwitch.branchCost MahlerQuadratic.harmonic
    simp [bit,nextAmp,e]
    rw [show half n = (2+f (n+1))/3 by linarith,show f n=(1+2*f (n+1))/3 by linarith,
      show 2*Real.pi*((2+f (n+1))/3) = 2*Real.pi-2*Real.pi/3*(1-f (n+1)) by ring,
      Real.cos_two_pi_sub,Real.sin_two_pi_sub]
    constructor <;> ring

noncomputable def seedPotential (n : ℕ) := potential (bit n) (amplitude n)
noncomputable def seedCorrection (n : ℕ) := MahlerSwitch.correction (bit n) (amplitude n)

private theorem step (n : ℕ) :
    1-1383/1000*(evenBit n:ℝ)+seedPotential (n+1)-seedPotential n ≤ harmonic (13/10) n ∧
    MahlerQuadratic.harmonic n ≤ 1+3*Real.pi/2*(f (n+1)-f n) -
      (51/100)*(MahlerQuadratic.switchBit n:ℝ)-seedCorrection (n+1)+seedCorrection n := by
  obtain ⟨l,u,v,w⟩ := data n
  obtain ⟨a,b⟩ := phases n
  have x := calibrated (bit n) (bit (n+1)) l u
  have y := MahlerSwitch.calibrated (bit n) (bit (n+1)) l u
  rw [v,w,←a] at x
  rw [v,w,←b] at y
  unfold seedCorrection seedPotential
  rcases bit_cases n with e|e <;> rcases bit_cases (n+1) with k|k <;>
    simp [bit,MahlerQuadratic.switchBit,e,k] at x y ⊢ <;> constructor <;> linarith

theorem orbit_bounds (N : ℕ) :
    N-1383/1000*(evens N:ℝ)+seedPotential N-seedPotential 0 ≤ total (13/10) N ∧
    MahlerQuadratic.projection N ≤ N+3*Real.pi/2*(f N-f 0) -
      51/100*(MahlerQuadratic.switches N:ℝ)-seedCorrection N+seedCorrection 0 := by
  induction N with
  | zero => simp [total,MahlerQuadratic.projection,MahlerQuadratic.switches,evens]
  | succ n ih =>
    have h : total (13/10) (n+1) = total (13/10) n + harmonic (13/10) n := sum_range_succ _ _
    have g : MahlerQuadratic.projection (n+1) = MahlerQuadratic.projection n +
      MahlerQuadratic.harmonic n := sum_range_succ _ _
    have s : MahlerQuadratic.switches (n+1) = MahlerQuadratic.switches n +
      MahlerQuadratic.switchBit n := sum_range_succ _ _
    rw [h,g,s,evens_step]
    push_cast
    constructor
    · linarith only [ih.1,(step n).1]
    · linarith only [ih.2,(step n).2]

private theorem end_bounds (n : ℕ) : 0 ≤ seedPotential n ∧ -0.06 ≤ seedCorrection n := by
  obtain ⟨l,u⟩ := amplitude_bounds n
  unfold seedPotential seedCorrection potential MahlerSwitch.correction
  cases h : bit n <;> simp [h]
  · constructor
    · nlinarith only [mul_nonneg l (by linarith : 0 ≤ 8.1666-5.5462*amplitude n)]
    · nlinarith only [sq_nonneg (amplitude n)]
  · constructor
    · nlinarith only [mul_nonneg l (by linarith : 0 ≤ 10.4423-14.7320*amplitude n)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr u)
        (by linarith : 0 ≤ 7.84-3.75*(amplitude n+2/3))]

private theorem start_bounds : seedPotential 0 < 2.252 ∧ seedCorrection 0 < 2.505 := by
  obtain ⟨l,u⟩ := seed_fraction_enclosure
  have e0 : bit 0 = true := by decide +kernel
  unfold seedPotential seedCorrection amplitude potential MahlerSwitch.correction
  simp [e0]
  have z : 0 ≤ 1-f 0 := by linarith
  have hi : 1-f 0 ≤ 0.135823 := by linarith
  constructor
  · nlinarith only [l,u,sq_nonneg ((1-f 0)-0.135823)]
  · nlinarith only [l,u,mul_nonneg (sub_nonneg.mpr hi) (add_nonneg z (by norm_num : (0:ℝ) ≤ 0.135823))]

theorem safe_of_projection (N : ℕ) (h : total (13/10) N ≤ 0.539*N-2.252) : N ≤ 3*evens N := by
  have : (N:ℝ) ≤ 3*(evens N:ℝ) := by
    linarith only [h,(orbit_bounds N).1,(end_bounds N).1,start_bounds.1]
  exact_mod_cast this

theorem first_failure (N : ℕ) (bad : N = 3*evens N+1) : 0.539*N-1.791 < total (13/10) N := by
  have rb : (N:ℝ)=3*(evens N:ℝ)+1 := by exact_mod_cast bad
  linarith only [rb,(orbit_bounds N).1,(end_bounds N).1,start_bounds.1]

theorem switch_upper (N : ℕ) :
    MahlerQuadratic.projection N < N+3.206 - 0.51*(MahlerQuadratic.switches N:ℝ) := by
  have u := (f_bounds N).2
  have s := seed_fraction_enclosure.1
  have d : f N-f 0 < 0.13583 := by linarith only [u,s]
  have m := mul_lt_mul_of_pos_left d Real.pi_pos
  linarith only [(orbit_bounds N).2,(end_bounds N).2,start_bounds.2,m,Real.pi_lt_d4]

#print axioms orbit_bounds
#print axioms safe_of_projection
#print axioms first_failure
#print axioms switch_upper

end Antihydra.MahlerSharp
