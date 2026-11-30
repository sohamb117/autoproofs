import proofs.Antihydra.OrbitWindow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

namespace Antihydra.MahlerOrbit

open Finset Filter Topology

/-- The bit removed by flooring 3h/2. -/
def p (n : ℕ) : ℕ := height n 8 % 2

private noncomputable def term (n j : ℕ) : ℝ := (p (n+j):ℝ)*(2/3:ℝ)^j

/-- Future rounding error after scaling back to time n. -/
noncomputable def d (n : ℕ) : ℝ := (1/3:ℝ)*∑' j, term n j

noncomputable def xi : ℝ := 8-d 0

noncomputable def f (n : ℕ) : ℝ := Int.fract (xi*(3/2:ℝ)^n)

private theorem p_le (n : ℕ) : p n ≤ 1 := by unfold p; omega

private theorem term_nonneg (n j : ℕ) : 0 ≤ term n j := by unfold term; positivity

private theorem term_le (n j : ℕ) : term n j ≤ (2/3:ℝ)^j := by
  unfold term
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast p_le (n+j))

private theorem geom_sum : Summable (fun j : ℕ => (2/3:ℝ)^j) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem sum_term (n : ℕ) : Summable (term n) :=
  Summable.of_nonneg_of_le (term_nonneg n) (term_le n) geom_sum

/-- Both parities occur after every starting time. -/
theorem both_parities (n : ℕ) : (∃ j, p (n+j)=0) ∧ ∃ j, p (n+j)=1 := by
  constructor
  · by_contra! no
    have h := odd_run_bound n (n+16) (fun j _ => by have := no j; unfold p at this; omega)
    omega
  · by_contra! no
    have event (j : ℕ) : height (n+j) 8 % 2 = 0 := by have := no j; unfold p at this; omega
    have scale (j : ℕ) : 2^j*height (n+j) 8 = 3^j*height n 8 := by
      induction j with
      | zero => simp
      | succ j ih =>
        have step : 2*height (n+(j+1)) 8=3*height (n+j) 8 := by
          rw [←Nat.add_assoc,height]
          have := event j
          omega
        calc _ = 2^j*(2*height (n+(j+1)) 8) := by rw [pow_succ]; ring
             _ = 3*(2^j*height (n+j) 8) := by rw [step]; ring
             _ = _ := by rw [ih,pow_succ]; ring
    let j := height n 8
    have co := ((by decide : Nat.Coprime 2 3).pow_left j).pow_right j
    have hd : 2^j ∣ height n 8 := co.dvd_of_dvd_mul_left ⟨_,(scale j).symm⟩
    have positive (k : ℕ) : 0 < height k 8 := by
      induction k with
      | zero => decide
      | succ k ih => rw [height]; omega
    have hi := Nat.le_of_dvd (positive n) hd
    exact (Nat.not_lt_of_ge hi) (Nat.lt_two_pow_self (n:=j))

theorem d_bounds (n : ℕ) : 0 < d n ∧ d n < 1 := by
  obtain ⟨⟨i,he⟩,⟨j,ho⟩⟩ := both_parities n
  have pos := (sum_term n).tsum_pos (term_nonneg n) j (by simp [term,ho])
  have lt := Summable.tsum_lt_tsum (term_le n)
    (show term n i < (2/3:ℝ)^i by simp [term,he]) (sum_term n) geom_sum
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)] at lt
  unfold d
  constructor <;> linarith

theorem d_series (n : ℕ) : d n = (1/3:ℝ)*∑' j, (p (n+j):ℝ)*(2/3:ℝ)^j := rfl

theorem d_step (n : ℕ) : 3*d n = p n + 2*d (n+1) := by
  have shift (j : ℕ) : term n (j+1) = (2/3:ℝ)*term (n+1) j := by
    unfold term
    rw [show n+(j+1) = n+1+j by omega,pow_succ]
    ring
  have h := (sum_term n).tsum_eq_zero_add
  simp only [shift,tsum_mul_left] at h
  simpa only [term,Nat.add_zero,pow_zero,mul_one] using
    (show 3*d n = term n 0 + 2*d (n+1) by unfold d; linarith)

private theorem height_step (n : ℕ) :
    2*(height (n+1) 8 : ℝ)+(p n:ℝ) = 3*(height n 8 : ℝ) := by
  exact_mod_cast (show 2*height (n+1) 8+p n=3*height n 8 by unfold p; rw [height]; omega)

theorem geometric_representation (n : ℕ) :
    xi*(3/2:ℝ)^n = (height n 8 : ℝ)-d n := by
  induction n with
  | zero => simp [xi,height]
  | succ n ih =>
    rw [pow_succ,←mul_assoc,ih]
    linarith [height_step n,d_step n]

theorem xi_limit : Tendsto (fun n : ℕ => (height n 8 : ℝ)*(2/3:ℝ)^n) atTop (𝓝 xi) := by
  have van : Tendsto (fun n : ℕ => d n*(2/3:ℝ)^n) atTop (𝓝 0) := squeeze_zero
    (fun n => mul_nonneg (d_bounds n).1.le (by positivity))
    (fun n => mul_le_of_le_one_left (by positivity) (d_bounds n).2.le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have res : Tendsto (fun n : ℕ => xi+d n*(2/3:ℝ)^n) atTop (𝓝 xi) := by
    simpa using (tendsto_const_nhds (x:=xi)).add van
  convert res using 1
  funext n
  rw [show (height n 8 : ℝ) = xi*(3/2:ℝ)^n+d n by linarith [geometric_representation n],
    add_mul,mul_assoc,←mul_pow]
  norm_num

theorem fract_eq (n : ℕ) : f n = 1-d n := by
  obtain ⟨hl,hu⟩ := d_bounds n
  apply Int.fract_eq_iff.mpr
  refine ⟨by linarith,by linarith,(height n 8:ℤ)-1,?_⟩
  rw [geometric_representation]
  push_cast
  ring

theorem digit_fract (n : ℕ) : 1-(p n:ℝ) = 3*f n-2*f (n+1) := by
  rw [fract_eq,fract_eq]
  linarith [d_step n]

/-- Exact boundary term for the average fractional part. -/
theorem even_sum (N : ℕ) :
    (evens N : ℝ) = ∑ j ∈ Finset.range N, f j + 2*(f 0-f N) := by
  induction N with
  | zero => simp [evens]
  | succ N ih =>
    have he : (evens (N+1):ℝ) = evens N + (1-(p N:ℝ)) := by
      rcases Nat.mod_two_eq_zero_or_one (height N 8) with h | h <;> simp [evens,p,h]
    rw [he,ih,Finset.sum_range_succ,digit_fract]
    ring

/-- The first three even seed heights force the initial point strictly
    above the half-interval in Mahler's definition of a Z-number. -/
theorem initial_frac : 19/27 < f 0 := by
  have a := d_step 0
  have b := d_step 1
  have c := d_step 2
  norm_num [p,height] at a b c
  rw [fract_eq]
  linarith [(d_bounds 3).2]

theorem safe_iff_fract :
    (∀ N, ¬haltedBy N 8) ↔ ∀ N : ℕ,
      (N:ℝ) ≤ 3 * (∑ j ∈ Finset.range N, f j) + 6*(f 0-f N) := by
  rw [seed8_safe_iff_density]
  apply forall_congr'
  intro N
  have h : (3:ℝ)*(evens N:ℝ)=3*(∑ j ∈ Finset.range N, f j)+6*(f 0-f N) := by
    rw [even_sum]; ring
  rw [←h]
  exact_mod_cast Iff.rfl

#print axioms xi_limit
#print axioms even_sum
#print axioms initial_frac

end Antihydra.MahlerOrbit
