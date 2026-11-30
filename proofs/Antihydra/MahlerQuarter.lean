import proofs.Antihydra.MahlerEffective

namespace Antihydra.MahlerQuarter

open Finset MahlerOrbit
open private height_floor from proofs.Antihydra.Proof

/-- Even-height digit. -/
def evenBit (n : ℕ) : ℕ := 1 - p n

theorem bit_cases (n : ℕ) : evenBit n = 0 ∨ evenBit n = 1 := by
  unfold evenBit p
  omega

private theorem bit_real (n : ℕ) : (evenBit n:ℝ) = 3*f n-2*f (n+1) := by
  rw [evenBit,Nat.cast_sub (show p n ≤ 1 by unfold p; omega)]
  simpa using digit_fract n

theorem f_bounds (n : ℕ) : 0 < f n ∧ f n < 1 := by
  rw [fract_eq]
  have H := d_bounds n
  constructor <;> linarith [H.1,H.2]

noncomputable def fracAt (k n : ℕ) : ℝ := Int.fract (xi*(3/2:ℝ)^n/k)

noncomputable abbrev half (n : ℕ) : ℝ := fracAt 2 n
noncomputable abbrev quarter (n : ℕ) : ℝ := fracAt 4 n

theorem fractional_cell (n k : ℕ) (hk : 0<k) :
    fracAt k n = (((height n 8-1)%k:ℕ)+f n)/(k:ℝ) := by
  apply Int.fract_eq_iff.mpr
  have kb : (0:ℝ)<k := by exact_mod_cast hk
  have hgt := (height_floor n).1
  have fm := f_bounds n
  have md := Nat.mod_lt (height n 8-1) hk
  have mdR : (((height n 8-1)%k:ℕ):ℝ)+1 ≤ k := by exact_mod_cast md
  have fp := fm.1
  refine ⟨by positivity,(div_lt_one kb).mpr (by linarith [fm.2]),((height n 8-1)/k:ℕ),?_⟩
  have id : (xi*(3/2:ℝ)^n) = (height n 8-1:ℕ)+f n := by
    rw [geometric_representation,fract_eq,Nat.cast_sub (by omega : 1≤height n 8)]
    norm_num
  have eu : (((height n 8-1)%k:ℕ):ℝ)+(k:ℝ)*(((height n 8-1)/k:ℕ):ℝ) =
      (height n 8-1:ℕ) := by exact_mod_cast Nat.mod_add_div (height n 8-1) k
  rw [id]
  change ((height n 8-1:ℕ)+f n)/(k:ℝ)-(((height n 8-1)%k:ℕ)+f n)/(k:ℝ) =
    (((height n 8-1)/k:ℕ):ℝ)
  rw [←sub_div,div_eq_iff kb.ne']
  linarith only [eu]

private theorem half_residue (n : ℕ) : (height (n+1) 8-1)%3 = 2*evenBit n := by
  have := (height_floor n).1
  rcases Nat.mod_two_eq_zero_or_one (height n 8) with hp|hp <;> simp only [evenBit,p,height,hp] <;> omega

private theorem quarter_residue (n : ℕ) :
    (height (n+2) 8-1)%9 = 3*evenBit n+5*evenBit (n+1) := by
  have := (height_floor n).1
  have bits : height n 8%4=0 ∨ height n 8%4=1 ∨ height n 8%4=2 ∨ height n 8%4=3 := by omega
  have h0 : height n 8%2 = (height n 8%4)%2 := by omega
  have h1 : 3*height n 8/2%2 = 3*(height n 8%4)/2%2 := by omega
  rcases bits with h|h|h|h <;> simp only [evenBit,p,height,h0,h1,h] <;> norm_num <;> omega

theorem half_digits (n : ℕ) : 3*half n = 2*evenBit n+f (n+1) := by
  have eq : half n = fracAt 3 (n+1) := by unfold half fracAt; rw [pow_succ]; congr 1; ring
  rw [eq,fractional_cell _ _ (by decide),half_residue]
  push_cast
  ring

theorem quarter_digits (n : ℕ) :
    9*quarter n = 3*evenBit n+5*evenBit (n+1)+f (n+2) := by
  have eq : quarter n = fracAt 9 (n+2) := by unfold quarter fracAt; rw [pow_add]; congr 1; ring
  rw [eq,fractional_cell _ _ (by decide),quarter_residue]
  push_cast
  ring

/-- The even bit is the carry when the quarter-scale point is added at half scale. -/
theorem carry (n : ℕ) : half (n+1) = half n + quarter n - evenBit n := by
  have h := half_digits n
  have j := half_digits (n+1)
  have q := quarter_digits n
  linarith [bit_real (n+1)]

theorem evens_step (n : ℕ) : evens (n+1) = evens n+evenBit n := by
  rcases Nat.mod_two_eq_zero_or_one (height n 8) with H | H <;> simp [evens,evenBit,p,H]

/-- An exact lift of the quarter-scale fractional-part sum. -/
theorem quarter_sum (N : ℕ) :
    half 0+∑ i ∈ range N, quarter i = evens N+half N := by
  induction N with
  | zero => simp [evens]
  | succ N ih =>
    rw [sum_range_succ,←add_assoc,ih,evens_step,Nat.cast_add]
    linarith [carry N]

theorem count_floor (N : ℕ) :
    ⌊half 0+∑ i ∈ range N, quarter i⌋ = (evens N:ℤ) := by
  rw [quarter_sum]
  apply Int.floor_eq_iff.mpr
  have lo := Int.fract_nonneg (xi*(3/2:ℝ)^N/2)
  have up := Int.fract_lt_one (xi*(3/2:ℝ)^N/2)
  change 0 ≤ half N at lo
  change half N < 1 at up
  push_cast
  constructor <;> linarith

theorem first_ninth (n : ℕ) :
    quarter n < 1/9 ↔ evenBit n=0 ∧ evenBit (n+1)=0 := by
  have H := quarter_digits n
  have F := f_bounds (n+2)
  rcases bit_cases n with a|a <;> rcases bit_cases (n+1) with b|b <;>
    simp [a,b] at H ⊢ <;> linarith [F.1,F.2]

theorem last_ninth (n : ℕ) :
    8/9 < quarter n ↔ evenBit n=1 ∧ evenBit (n+1)=1 := by
  have H := quarter_digits n
  have F := f_bounds (n+2)
  rcases bit_cases n with a|a <;> rcases bit_cases (n+1) with b|b <;>
    simp [a,b] at H ⊢ <;> linarith [F.1,F.2]

/-- A single residue class detects four consecutive odd heights. -/
theorem four_odd (n : ℕ) :
    height n 8 % 16 = 1 ↔
      evenBit n=0 ∧ evenBit (n+1)=0 ∧ evenBit (n+2)=0 ∧ evenBit (n+3)=0 := by
  simp only [evenBit,p,height]
  omega

/-- Excess of visits to the first ninth over its reflection. -/
noncomputable def imbalance (N : ℕ) : ℤ :=
    ∑ n ∈ range N, ((if quarter n < 1/9 then (1:ℤ) else 0) -
      (if 8/9 < quarter n then 1 else 0))

theorem imbalance_sum (N : ℕ) :
    imbalance N = (N:ℤ) - 2*evens N + 1 - evenBit N := by
  have bit0 : evenBit 0 = 1 := by decide
  induction N with
  | zero => simp [imbalance,evens,bit0]
  | succ N ih =>
    simp only [imbalance,sum_range_succ] at ih ⊢
    rw [ih,evens_step]
    simp only [first_ninth,last_ninth]
    rcases bit_cases N with a|a <;> rcases bit_cases (N+1) with b|b <;>
      simp [a,b] <;> omega

theorem safe_of_imbalance {N : ℕ} (H : 3*imbalance N ≤ (N:ℤ)) : N ≤ 3*evens N := by
  rw [imbalance_sum] at H
  rcases bit_cases N with a|a <;> omega

#print axioms count_floor
#print axioms safe_of_imbalance
#print axioms four_odd

end Antihydra.MahlerQuarter
