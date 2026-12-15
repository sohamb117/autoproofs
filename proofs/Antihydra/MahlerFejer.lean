import proofs.Antihydra.MahlerReflection
import Mathlib.Data.Real.Pi.Bounds

namespace Antihydra.MahlerQuarter

open Finset MahlerOrbit
open private height_floor from proofs.Antihydra.Proof

/-- The ordinary real coordinate at the sixteenth scale. -/
noncomputable abbrev sixteenth (n : ℕ) : ℝ := fracAt 16 n

/-- Four consecutive odd steps occupy the initial cell of length 1/81. -/
theorem first_eightyfirst (n : ℕ) :
    sixteenth n < 1/81 ↔ height n 8 % 16 = 1 := by
  have scale : sixteenth n = fracAt 81 (n+4) := by
    unfold sixteenth fracAt
    rw [pow_add]
    congr 1
    ring
  rw [scale,fractional_cell _ _ (by decide)]
  have b := f_bounds (n+4)
  have id : (height (n+4) 8-1)%81 = 0 ↔ height n 8%16=1 := by
    have hn := (height_floor n).1
    simp only [height]
    omega
  constructor
  · intro h
    apply id.mp
    by_contra! nz
    have one : 1 ≤ (height (n+4) 8-1)%81 := by omega
    have realOne : (1:ℝ) ≤ ((height (n+4) 8-1)%81:ℕ) := by exact_mod_cast one
    norm_num at h
    linarith [b.1]
  · intro h
    rw [id.mpr h]
    push_cast
    norm_num
    linarith [b.2]

noncomputable def kernel (x : ℝ) : ℝ :=
  ((∑ j ∈ range 32, Real.cos (Real.pi*((2:ℝ)*j-31)*(x-1/162)))/32)^2

private theorem grid_sq :
    (∑ j ∈ range 32, ((2:ℝ)*j-31)^2) = 10912 := by
  norm_num [sum_range_succ]

/-- A positive degree-31 trigonometric polynomial is large on the entire cell. -/
theorem kernel_cell {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1/81) :
    (87:ℝ)/100 ≤ kernel x := by
  let t := x-1/162
  have left : -(1/162:ℝ) ≤ t := by dsimp [t]; linarith
  have right : t ≤ (1/162:ℝ) := by dsimp [t]; linarith
  have tsq : t^2 ≤ (1/162:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr right) (sub_nonneg.mpr left)]
  have psq : Real.pi^2 ≤ 10 := by
    have p := Real.pi_lt_d2
    have q := mul_self_le_mul_self Real.pi_pos.le p.le
    nlinarith
  have prod : Real.pi^2*t^2 ≤ 10*(1/162:ℝ)^2 :=
    mul_le_mul psq tsq (sq_nonneg _) (by norm_num)
  have term (j : ℕ) : 1-(Real.pi^2*t^2/2)*((2:ℝ)*j-31)^2 ≤
        Real.cos (Real.pi*((2:ℝ)*j-31)*t) := by
    convert Real.one_sub_sq_div_two_le_cos (x := Real.pi*((2:ℝ)*j-31)*t) using 1
    ring
  have sum := sum_le_sum (fun j (_ : j∈range 32) => term j)
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,grid_sq] at sum
  norm_num at sum
  have lb : (467:ℝ)/500 ≤ (∑ j ∈ range 32, Real.cos (Real.pi*((2:ℝ)*j-31)*t))/32 := by
    linarith
  have sq := mul_self_le_mul_self (show (0:ℝ)≤467/500 by norm_num) lb
  unfold kernel
  dsimp only [t] at sq
  nlinarith

theorem real_majorant (n : ℕ) :
    (runDigit n:ℝ) ≤ 100/87*kernel (sixteenth n) := by
  by_cases h : height n 8%16=1
  · have b := kernel_cell (x:=sixteenth n) (Int.fract_nonneg _) ((first_eightyfirst n).2 h).le
    simp [runDigit,h]
    linarith
  · simp [runDigit,h,kernel]
    positivity

/-- The entire loss in the linear bound is an explicit real-place sum. -/
noncomputable def observableSum (N : ℕ) : ℝ := ∑ n ∈ range N,
    (reflection (quarter n)/2 + 40/87*kernel (sixteenth n))

theorem real_lower (N : ℕ) :
    (2/5:ℝ)*N - observableSum N + (1-(evenBit N:ℝ))/2 ≤ evens N := by
  have b := reflection_bound N
  have m := sum_le_sum (fun n (_ : n ∈ range N) => real_majorant n)
  simp only [←mul_sum] at m
  unfold fourRuns moment at b
  push_cast at b
  unfold observableSum
  simp only [sum_add_distrib,div_eq_mul_inv,←sum_mul,←mul_sum]
  linarith

theorem safe_of_observable {N : ℕ} (h : 15*observableSum N ≤ N) :
    N ≤ 3*evens N := by
  have e : (evenBit N:ℝ) ≤ 1 := by rcases bit_cases N with b|b <;> simp [b]
  exact_mod_cast (show (N:ℝ) ≤ 3*(evens N:ℝ) by linarith [real_lower N])

#print axioms first_eightyfirst
#print axioms kernel_cell
#print axioms real_lower
#print axioms safe_of_observable

end Antihydra.MahlerQuarter
