import proofs.Antihydra.MahlerEffective
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Antihydra.MahlerOrbit

open Finset

/-- The real-place pair centered on its balanced value. -/
noncomputable def pair (h n : ℕ) : ℝ := f n + f (n+h) - 1

/-- The unnormalized second moment at lag h. -/
noncomputable def pairEnergy (N h : ℕ) : ℝ := ∑ n ∈ range N, (pair h n)^2

noncomputable def window (a h : ℕ) : ℝ := ∑ n ∈ range h, f (a+n)

/-- Moving the pair sum back to zero contributes only the two end windows. -/
theorem pair_sum (N h : ℕ) :
    2*(evens N:ℝ) - N = (∑ n ∈ range N, pair h n) +
      window 0 h - window N h + 4*(f 0 - f N) := by
  have hs := sum_range_add f N h
  have ht := sum_range_add f h N
  rw [Nat.add_comm h N] at ht
  have sh : (∑ n ∈ range N, f (n+h)) = ∑ n ∈ range N, f (h+n) := by
    congr 1
    ext n
    rw [Nat.add_comm]
  simp only [pair,window,sum_sub_distrib,sum_add_distrib,sum_const,card_range,
    nsmul_eq_mul,mul_one,Nat.zero_add,sh]
  linarith [even_sum N]

private theorem boundary_upper (N : ℕ) : window N 6 + 4*f N ≤ 10 := by
  have fu (n : ℕ) : f n ≤ 1 := by rw [fract_eq]; linarith [(d_bounds n).1]
  have hw : window N 6 ≤ ∑ n ∈ range 6, (1:ℝ) := sum_le_sum fun n _ => fu (N+n)
  norm_num at hw
  linarith [fu N]

/-- Seed-specific lower bound for the starting boundary term at lag six. -/
theorem initial_six : (7884:ℝ)/1000 < window 0 6 + 4*f 0 := by
  have step (i : ℕ) : 1-(height i 8%2:ℕ) = (3*f i-2*f (i+1):ℝ) := digit_fract i
  have h0 := step 0
  have h1 := step 1
  have h2 := step 2
  have h3 := step 3
  have h4 := step 4
  norm_num [height] at h0 h1 h2 h3 h4
  norm_num [window,sum_range_succ]
  linarith [seed_fraction_enclosure.1]

theorem pair_cauchy (N h : ℕ) :
    (∑ n ∈ range N, pair h n)^2 ≤ N*pairEnergy N h := by
  simpa [pairEnergy] using (sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) (pair h))

/-- The observed energy at a single prefix controls its even-height count. -/
theorem energy_lower {N : ℕ} (energy : 100*pairEnergy N 6 ≤ 11*N) :
    (401:ℝ)/1200*N-(1058:ℝ)/1000 < evens N := by
  let S := ∑ n ∈ range N, pair 6 n
  have h := pair_cauchy N 6
  have n0 : (0:ℝ) ≤ N := by positivity
  have hq := mul_le_mul_of_nonneg_left energy n0
  have bound : -(199:ℝ)/600*N ≤ S := by
    by_contra! H
    have sq := mul_self_lt_mul_self (show 0 ≤ (199:ℝ)/600*N by positivity)
      (show (199:ℝ)/600*N < -S by linarith)
    change S^2 ≤ _ at h
    nlinarith [sq_nonneg (N:ℝ)]
  have id := pair_sum N 6
  change _ = S + _ - _ + _ at id
  linarith [initial_six,boundary_upper N]

/-- Above 1,270 rounds the lag-six bound alone already implies safety. -/
theorem safe_prefix_of_energy {N : ℕ} (hn : 1270 ≤ N)
    (energy : 100*pairEnergy N 6 ≤ 11*N) : N ≤ 3*evens N := by
  have hn' : (1270:ℝ) ≤ N := by exact_mod_cast hn
  exact_mod_cast (show (N:ℝ) ≤ 3*(evens N:ℝ) by linarith [energy_lower energy])

/-- Only the unverified tail energy bound lies outside the existing finite certificate. -/
theorem safe_of_tail_energy (energy : ∀ N : ℕ, 1571160 < N → 100*pairEnergy N 6 ≤ 11*N) :
    ∀ N, ¬haltedBy N 8 := by
  rw [seed8_safe_iff_density]
  intro N
  by_cases hn : N ≤ 1571160
  · exact SeedMillion.prefix_bound hn
  · exact safe_prefix_of_energy (by omega) (energy N (by omega))

/-- A sparse schedule of checkpoints with asymptotic ratio 501/500. -/
def checkTime (start : ℕ) : ℕ → ℕ
  | 0 => start
  | k+1 => checkTime start k + checkTime start k / 500

/-- Between consecutive checkpoints all evens counted so far are retained.
    This only requires the energy bound on a logarithmic number of prefixes
    up to any given height. -/
theorem safe_of_checkpoint_energy {start : ℕ} (large : 6350 ≤ start)
    (initial : ∀ n ≤ start, n ≤ 3*evens n)
    (energy : ∀ k : ℕ, 100*pairEnergy (checkTime start k) 6 ≤ 11*checkTime start k) :
    ∀ N, ¬haltedBy N 8 := by
  have lo (k : ℕ) : start+k ≤ checkTime start k := by
    induction k with
    | zero => simp [checkTime]
    | succ k ih =>
      rw [checkTime]
      omega
  have mono : Monotone evens := by
    apply monotone_nat_of_le_succ
    intro n
    rw [evens]
    omega
  have all (k : ℕ) : ∀ n ≤ checkTime start k, n ≤ 3*evens n := by
    induction k with
    | zero => exact initial
    | succ k ih =>
      intro n hn
      by_cases early : n ≤ checkTime start k
      · exact ih n early
      · let m := checkTime start k
        change n ≤ m+m/500 at hn
        have pos : 6350 ≤ m := by dsimp [m]; have := lo k; omega
        have count := mono (le_of_not_ge early)
        have cr : (evens m:ℝ) ≤ evens n := by exact_mod_cast count
        have h := energy_lower (energy k)
        change (401:ℝ)/1200*m-1058/1000 < evens m at h
        have ul : 500*n ≤ 501*m := by omega
        have ul' : (500:ℝ)*n ≤ 501*m := by exact_mod_cast ul
        have pos' : (6350:ℝ) ≤ m := by exact_mod_cast pos
        exact_mod_cast (show (n:ℝ) ≤ 3*(evens n:ℝ) by linarith)
  rw [seed8_safe_iff_density]
  intro N
  exact all N N (by have := lo N; omega)

#print axioms safe_of_checkpoint_energy

#print axioms safe_of_tail_energy

end Antihydra.MahlerOrbit
