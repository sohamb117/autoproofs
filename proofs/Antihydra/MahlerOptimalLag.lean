import proofs.Antihydra.MahlerOptimal

namespace Antihydra.MahlerOptimal

open Finset MahlerOrbit MahlerQuarter MahlerQuadratic
open private bit amplitude nextAmp data phases from proofs.Antihydra.MahlerSharp
open private one_step terminal initial from proofs.Antihydra.MahlerOptimal
open private cs_bounds from proofs.Antihydra.MahlerOptimalBounds
open private bit_real from proofs.Antihydra.MahlerQuarter
open private lagCount_succ from proofs.Antihydra.MahlerLagCounts

private def rise (n : ℕ) : ℕ :=
  if evenBit n = evenBit (n+1) ∧ evenBit (n+1) ≠ evenBit (n+2) then 1 else 0

private def rises (N : ℕ) := ∑ n ∈ range N, rise n

private theorem rises_identity (N : ℕ) :
    2*rises N = lagCount false 2 N + switchBit N := by
  induction N with
  | zero => decide
  | succ n ih =>
    rw [show rises (n+1) = rises n+rise n from sum_range_succ _ _,lagCount_succ]
    rcases Nat.mod_two_eq_zero_or_one (height n 8) with e|e <;>
      rcases Nat.mod_two_eq_zero_or_one (height (n+1) 8) with d|d <;>
      rcases Nat.mod_two_eq_zero_or_one (height (n+2) 8) with k|k <;>
      simp [matchAt,rise,switchBit,evenBit,p,e,d,k] at ih ⊢ <;> omega

private theorem extra_step (n : ℕ) :
    1-penalty*(evenBit n:ℝ)+seedPotential (n+1)-seedPotential n+(rise n:ℝ)/500
      ≤ MahlerSharp.harmonic (13/10) n := by
  have base := one_step n
  by_cases h : evenBit n=evenBit (n+1) ∧ evenBit (n+1)≠evenBit (n+2)
  · obtain ⟨l,u,v,w⟩ := data n
    have bb : bit n=bit (n+1) := by simp [bit,h.1]
    rw [if_pos bb] at l u v
    have eq := equal_slack (bit n) l u
    rw [←(phases n).1,w,v] at eq
    obtain ⟨fl,fu⟩ := f_bounds (n+3)
    have a := bit_real (n+1)
    have b := bit_real (n+2)
    rcases bit_cases n with e|e <;> rcases bit_cases (n+1) with d|d <;>
      rcases bit_cases (n+2) with k|k <;>
      simp [bit,nextAmp,amplitude,seedPotential,rise,e,d,k] at h eq a b ⊢ <;> linarith
  · simpa [rise,h] using base

/-- At the optimal real-place slope each lag-two disagreement pays an additional
    1/1000 in the lower estimate of the projected harmonic. -/
theorem attained_with_lag (N : ℕ) :
    N-penalty*(evens N:ℝ)+seedPotential N-seedPotential 0+
        (lagCount false 2 N:ℝ)/1000 ≤ MahlerSharp.total (13/10) N := by
  have lb (M : ℕ) :
      M-penalty*(evens M:ℝ)+seedPotential M-seedPotential 0+
        (rises M:ℝ)/500 ≤ MahlerSharp.total (13/10) M := by
    induction M with
    | zero => simp [evens,rises,MahlerSharp.total]
    | succ n ih =>
      have g : MahlerSharp.total (13/10) (n+1) = MahlerSharp.total (13/10) n+
          MahlerSharp.harmonic (13/10) n := sum_range_succ _ _
      rw [g,evens_step,show rises (n+1)=rises n+rise n from sum_range_succ _ _]
      push_cast
      linarith only [ih,extra_step n]
  have id : 2*(rises N:ℝ) = (lagCount false 2 N:ℝ)+(switchBit N:ℝ) := by exact_mod_cast rises_identity N
  linarith only [lb N,id,show (0:ℝ) ≤ switchBit N by positivity]

theorem safe_with_lag (N : ℕ) (h : MahlerSharp.total (13/10) N ≤
    slope*N-2.64+(lagCount false 2 N:ℝ)/1000) : N ≤ 3*evens N := by
  by_contra! neg
  have nr : 3*(evens N:ℝ)<N := by exact_mod_cast neg
  have pp : 0 < penalty := by unfold penalty; linarith only [cs_bounds.2.1]
  have g := mul_pos pp (by linarith only [nr] : 0 < (N:ℝ)/3-(evens N:ℝ))
  have sl : slope = 1-penalty/3 := by unfold slope penalty; ring
  rw [sl] at h
  nlinarith only [attained_with_lag N,terminal N,initial,h,g]

private theorem lag128 : lagCount false 2 128 = 67 := by decide +kernel

theorem first_failure_dyadic {N k : ℕ} (size : 128*2^k ≤ N) (bad : N=3*evens N+1) :
    slope*N-2.18+(67+(k:ℝ))/1000 < MahlerSharp.total (13/10) N := by
  have nr : (N:ℝ)=3*(evens N:ℝ)+1 := by exact_mod_cast bad
  have g := congrArg (fun z:ℝ => penalty*z) nr
  change penalty*(N:ℝ) = penalty*(3*(evens N:ℝ)+1) at g
  have count := lag_count_growth (h:=2) (s:=128) (by decide) (by decide) size false
  rw [lag128] at count
  have realCount : 67+(k:ℝ) ≤ (lagCount false 2 N:ℝ) := by exact_mod_cast count
  have pl : 1.3819 ≤ penalty := by unfold penalty; linarith only [cs_bounds.2.1]
  have sl : slope = 1-penalty/3 := by unfold slope penalty; ring
  rw [sl]
  nlinarith only [attained_with_lag N,terminal N,initial,g,pl,realCount]

#print axioms attained_with_lag
#print axioms safe_with_lag
#print axioms first_failure_dyadic

end Antihydra.MahlerOptimal
