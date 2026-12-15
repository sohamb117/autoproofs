import proofs.Antihydra.MahlerHarmonicCertificate

namespace Antihydra.MahlerHarmonic

open Finset MahlerOrbit MahlerQuarter

set_option maxHeartbeats 2000000

noncomputable def projected (x : ℝ) : ℝ := Real.cos (2*Real.pi*x) + 2*Real.sin (2*Real.pi*x)

noncomputable def harmonicSum (N : ℕ) : ℝ := ∑ n ∈ range N, projected (half n)

private theorem first_quadrant {x : ℝ} (lo : 0≤x) (hi : x≤1/4) :
    1 ≤ projected x := by
  let t := 2*Real.pi*x
  have tl : 0≤t := by dsimp [t]; positivity
  have th : t≤Real.pi/2 := by
    dsimp [t]
    linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le]
  have cs := Real.cos_nonneg_of_mem_Icc (x:=t) ⟨by linarith only [tl,Real.pi_pos],th⟩
  have ss := Real.sin_nonneg_of_mem_Icc (x:=t) ⟨tl,by linarith only [th,Real.pi_pos]⟩
  have pair : 1 ≤ Real.cos t+Real.sin t := by
    by_contra! small
    nlinarith only [Real.sin_sq_add_cos_sq t,mul_nonneg cs ss,
      mul_pos (sub_pos.mpr small) (by linarith only [cs,ss] : 0<1+(Real.cos t+Real.sin t))]
  change 1 ≤ Real.cos t+2*Real.sin t
  linarith only [pair,ss]

theorem projected_lower (n : ℕ) : (localLow (word 11 n):ℝ) ≤ projected (half n) := by
  let w := word 11 n
  change (localLow w:ℝ) ≤ _
  have c := edge_certificate w (word_lt 11 n)
  rcases c with ⟨q,l,r,unused⟩
  clear unused
  unfold localLow
  split_ifs with h
  · have b := half_bounds n
    change (leftEnd w:ℝ) ≤ _ ∧ _ ≤ (leftEnd w:ℝ)+width at b
    rw [h,show leftEnd 0=0 by decide +kernel] at b
    have small : width ≤ 1/4 := by decide +kernel
    have s := (Rat.cast_le (K:=ℝ)).2 small
    push_cast at s
    rw [Rat.cast_one]
    apply first_quadrant (x:=half n) (by simpa using b.1)
    simpa using b.2.trans (by simpa using s)
  · let z := 2*Real.pi*half n-(quadrant w:ℝ)*Real.pi/2
    have phase := phase_bounds n
    have B := trig_bounds (phaseLo w) (phaseHi w) l r phase.1 phase.2
    change (cosLower _ _:ℝ) ≤ Real.cos z ∧ Real.cos z ≤ (cosUpper _ _:ℝ) ∧
      (sinLower _ _:ℝ) ≤ Real.sin z ∧ Real.sin z ≤ (sinUpper _ _:ℝ) at B
    have eq : 2*Real.pi*half n = z+(quadrant w:ℝ)*Real.pi/2 := by dsimp [z]; ring
    unfold projected
    rw [eq]
    interval_cases k : quadrant w <;> dsimp only <;> push_cast
    · norm_num
      linarith only [B.1,B.2.2.1]
    · norm_num [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
      linarith only [B.1,B.2.2.2]
    · rw [show (2:ℝ)*Real.pi/2 = Real.pi by ring,Real.cos_add_pi,Real.sin_add_pi]
      linarith only [B.2.1,B.2.2.2]
    · rw [show z+3*Real.pi/2 = (z+Real.pi)+Real.pi/2 by ring]
      rw [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,Real.sin_add_pi,Real.cos_add_pi]
      linarith only [B.2.1,B.2.2.1]
    · rw [show (4:ℝ)*Real.pi/2 = 2*Real.pi by ring,Real.cos_add_two_pi,Real.sin_add_two_pi]
      linarith only [B.1,B.2.2.1]

/-- Telescoping the certified ten-bit potentials leaves only one first harmonic. -/
theorem accumulated (N : ℕ) :
    (potential (word 10 N):ℝ)-potential (word 10 0) ≤
      10000*(3*(evens N:ℝ)+2*harmonicSum N-2*N) := by
  induction N with
  | zero => norm_num [evens,harmonicSum]
  | succ N ih =>
    have W := word_lt 11 N
    obtain ⟨_,_,_,c⟩ := edge_certificate (word 11 N) W
    have s := word_halves 10 N
    have initialWord := word_mod 10 N
    norm_num at initialWord
    rw [s.1,s.2,initialWord] at c
    have edge := (Rat.cast_le (K:=ℝ)).2 c
    push_cast at edge
    have cur := projected_lower N
    unfold harmonicSum at ih ⊢
    rw [sum_range_succ,evens_step]
    push_cast
    linarith

/-- Effective seed-specific linear term, with a single real Fourier projection. -/
theorem harmonic_bound (N : ℕ) :
    2*(N:ℝ)-2*harmonicSum N-35973/5000 ≤ 3*evens N := by
  have init : potential (word 10 0) = 0 := by decide +kernel
  have low := potential_lower ⟨word 10 N,word_lt 10 N⟩
  change -71946 ≤ potential (word 10 N) at low
  have realLow : (-71946:ℝ) ≤ potential (word 10 N) := by exact_mod_cast low
  have s := accumulated N
  rw [init] at s
  push_cast at s
  linarith

theorem safe_of_first_harmonic (N : ℕ)
    (h : 2*harmonicSum N ≤ N-35973/5000) : N ≤ 3*evens N := by
  exact_mod_cast (show (N:ℝ) ≤ 3*(evens N:ℝ) by linarith [harmonic_bound N])

#print axioms harmonic_bound
#print axioms safe_of_first_harmonic

end Antihydra.MahlerHarmonic
