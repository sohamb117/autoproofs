import proofs.Antihydra.MahlerQuadratic
import proofs.Antihydra.MahlerLagCounts
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Antihydra.MahlerFourierLoss

open Finset MahlerOrbit MahlerQuarter MahlerQuadratic
open private lagCount_succ from proofs.Antihydra.MahlerLagCounts
open private bit_real from proofs.Antihydra.MahlerQuarter

/-- Squared modulus of the p=1/4 Bernoulli Fourier factor. -/
noncomputable def factor (t : ℝ) : ℝ := (5+3*Real.cos (2*Real.pi*t))/8
noncomputable def loss (N : ℕ) : ℝ := ∑ n ∈ range N, -Real.log (factor (f n))
private noncomputable def dist (n : ℕ) : ℝ := |f n-(evenBit n:ℝ)|

private theorem factor_range (t : ℝ) : 1/4 ≤ factor t ∧ factor t ≤ 1 := by
  unfold factor
  constructor <;> linarith [Real.neg_one_le_cos (2*Real.pi*t),Real.cos_le_one (2*Real.pi*t)]

private theorem factor_flip (t : ℝ) : factor (1-t)=factor t := by
  unfold factor
  rw [show 2*Real.pi*(1-t) = 2*Real.pi-2*Real.pi*t by ring,Real.cos_two_pi_sub]

private theorem cos_distance (t : ℝ) (ht : 0 ≤ t) : 1-Real.cos t ≤ t := by
  let z := Real.sin (t/2)
  have h := Real.abs_sin_le_abs (x := t/2)
  rw [abs_of_nonneg (by linarith : 0 ≤ t/2)] at h
  have h₁ : |z| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  have sq := Real.sin_sq_eq_half_sub (t/2)
  rw [show 2*(t/2)=t by ring] at sq
  have p := mul_le_mul_of_nonneg_left h₁ (abs_nonneg z)
  rw [← sq_abs] at sq
  change |z|^2 = _ at sq
  change |z| ≤ _ at h
  nlinarith only [p,sq,h]

private theorem single_loss (n : ℕ) : -Real.log (factor (f n)) ≤ 3*Real.pi*dist n := by
  obtain ⟨lo,hi⟩ := f_bounds n
  have eq : factor (dist n) = factor (f n) := by
    rcases bit_cases n with e|e
    · simp [dist,e,abs_of_pos lo]
    · simpa [dist,e,abs_of_neg (by linarith : f n-1<0),neg_sub] using factor_flip (f n)
  have r := factor_range (f n)
  have p : 0 < factor (f n) := by linarith [r.1]
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at l
  have inv : (factor (f n))⁻¹ ≤ 4 := (inv_le_comm₀ p (by norm_num)).2 (by linarith [r.1])
  have db := cos_distance (2*Real.pi*dist n) (mul_nonneg (by positivity) (abs_nonneg _))
  have m := mul_le_mul_of_nonneg_right inv (sub_nonneg.mpr r.2)
  have c : 1-factor (f n) ≤ (3/4)*Real.pi*dist n := by rw [←eq]; unfold factor; linarith only [db]
  have ident : (factor (f n))⁻¹*(1-factor (f n)) = (factor (f n))⁻¹-1 := by field_simp
  rw [ident] at m
  linarith only [l,m,c]

private theorem dist_step (n : ℕ) :
    3*dist n ≤ 2*dist (n+1)+2*(switchBit n:ℝ) := by
  have b := bit_real n
  obtain ⟨l,u⟩ := f_bounds n
  obtain ⟨ll,uu⟩ := f_bounds (n+1)
  rcases bit_cases n with e|e <;> rcases bit_cases (n+1) with k|k <;>
    simp [dist,switchBit,e,k,abs_of_pos l,abs_of_pos ll,abs_of_neg (by linarith : f n-1<0),
      abs_of_neg (by linarith : f (n+1)-1<0)] at b ⊢ <;> linarith

private theorem dist_sum (N : ℕ) :
    (∑ n ∈ range N, dist n) ≤ 2*(switches N:ℝ) + 2*(dist N-dist 0) := by
  induction N with
  | zero => simp [switches]
  | succ n ih =>
    rw [sum_range_succ,show switches (n+1) = switches n + switchBit n from sum_range_succ _ _]
    push_cast
    linarith only [ih,dist_step n]

private theorem switch_factor (n : ℕ) (sw : evenBit n ≠ evenBit (n+1)) :
    factor (f n) ≤ 13/16 := by
  have a := bit_real n
  have b := bit_real (n+1)
  obtain ⟨lo,hi⟩ := f_bounds ((n+1)+1)
  have inside : 1/6 ≤ f n ∧ f n ≤ 5/6 := by
    rcases bit_cases n with e|e <;> rcases bit_cases (n+1) with k|k <;>
      simp [e,k] at sw a b <;> constructor <;> linarith
  have half (u : ℝ) (ul : 1/6 ≤ u) (uh : u ≤ 1/2) : factor u ≤ 13/16 := by
    have p := Real.pi_pos.le
    have c := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi/3)
      (by nlinarith only [mul_nonneg p (sub_nonneg.mpr uh)] : 2*Real.pi*u ≤ Real.pi)
      (by nlinarith only [mul_nonneg p (sub_nonneg.mpr ul)] : Real.pi/3 ≤ 2*Real.pi*u)
    rw [Real.cos_pi_div_three] at c
    unfold factor
    linarith
  rcases le_total (f n) (1/2) with h|h
  · exact half _ inside.1 h
  · rw [←factor_flip]
    exact half _ (by linarith [inside.2]) (by linarith)

private theorem lower_step (n : ℕ) :
    (switchBit n:ℝ)*Real.log (16/13) ≤ -Real.log (factor (f n)) := by
  have r := factor_range (f n)
  have p : 0 < factor (f n) := by linarith [r.1]
  by_cases h : evenBit n = evenBit (n+1)
  · simp [switchBit,h]
    exact Real.log_nonpos p.le r.2
  · have l := Real.log_le_log p (switch_factor n h)
    have id : Real.log (16/13) = -Real.log (13/16) := by
      rw [←Real.log_inv]; congr 1; norm_num
    rw [id]
    simp [switchBit,h,l]

/-- Effective equivalence between nonconstant neighboring digits and the negative
    logarithm of the finite Fourier product on the actual seed frequency ray. -/
theorem comparison (N : ℕ) :
    (switches N:ℝ)*Real.log (16/13) ≤ loss N ∧ loss N ≤ 6*Real.pi*(switches N+1) := by
  constructor
  · induction N with
    | zero => simp [switches,loss]
    | succ n ih =>
      have a : switches (n+1) = switches n+switchBit n := sum_range_succ _ _
      have b : loss (n+1) = loss n + -Real.log (factor (f n)) := sum_range_succ _ _
      rw [a,b]
      push_cast
      linarith only [ih,lower_step n]
  · have step : loss N ≤ (3*Real.pi)*(∑ n ∈ range N, dist n) := by
      unfold loss; rw [mul_sum]; exact sum_le_sum (fun n _ => single_loss n)
    have d : dist N ≤ 1 := by
      obtain ⟨l,u⟩ := f_bounds N
      rcases bit_cases N with e|e <;> simp [dist,e,abs_of_pos l,abs_of_neg (by linarith : f N-1<0)] <;> linarith
    have t := dist_sum N
    have dl : 0 ≤ dist 0 := abs_nonneg _
    have bound : (∑ n ∈ range N, dist n) ≤ 2*((switches N:ℝ)+1) := by linarith only [d,t,dl]
    linarith only [step,mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 3*Real.pi)]

theorem switches_as_lag (N : ℕ) : switches N = lagCount false 1 N := by
  induction N with
  | zero => simp [switches,lagCount]
  | succ n ih =>
    rw [show switches (n+1) = switches n+switchBit n from sum_range_succ _ _,lagCount_succ,ih]
    rcases Nat.mod_two_eq_zero_or_one (height n 8) with e|e <;>
      rcases Nat.mod_two_eq_zero_or_one (height (n+1) 8) with k|k <;>
      simp [matchAt,switchBit,evenBit,p,e,k]

set_option maxRecDepth 4096 in
private theorem switches128 : switches 128 = 64 := by decide +kernel

/-- A seed-specific bound valid beyond every certified dyadic checkpoint. -/
theorem dyadic_seed {N k : ℕ} (size : 128*2^k ≤ N) :
    projection N < N + 641/1000 - (64+(k:ℝ))/40 ∧
    (64+(k:ℝ))*Real.log (16/13) ≤ loss N := by
  have n := lag_count_growth (h := 1) (s := 128) (by decide) (by decide) size false
  rw [←switches_as_lag,←switches_as_lag,switches128] at n
  have nr : 64+(k:ℝ) ≤ (switches N:ℝ) := by exact_mod_cast n
  constructor
  · linarith only [seed_upper N,nr]
  · exact (mul_le_mul_of_nonneg_right nr (Real.log_nonneg (by norm_num))).trans (comparison N).1

#print axioms comparison
#print axioms dyadic_seed

end Antihydra.MahlerFourierLoss
