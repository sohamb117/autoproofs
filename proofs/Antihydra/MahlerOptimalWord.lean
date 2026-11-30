import proofs.Antihydra.MahlerOptimalUpper
import proofs.Antihydra.MahlerHarmonicBounds

namespace Antihydra.MahlerOptimalWord

open Finset MahlerOrbit MahlerQuarter MahlerHarmonic

/-- Rational upper endpoint for the b=13/10 harmonic on an eleven-bit word. -/
def localUpper (w : ℕ) : ℚ :=
  let k := quadrant w
  let l := phaseLo w
  let r := phaseHi w
  match k with
  | 0 => cosUpper l r+13/10*sinUpper l r
  | 1 => 13/10*cosUpper l r-sinLower l r
  | 2 => -cosLower l r-13/10*sinLower l r
  | 3 => sinUpper l r-13/10*cosLower l r
  | _ => cosUpper l r+13/10*sinUpper l r

def score (w : ℕ) : ℤ := ⌈10000*localUpper w⌉

private theorem trunc_range (k w : ℕ) : 0 ≤ trunc k w ∧ trunc k w ≤ 1-(2/3:ℚ)^k := by
  induction k generalizing w with
  | zero => simp [trunc]
  | succ k ih =>
    have h := ih (w/2)
    have lo : (0:ℚ) ≤ (w%2:ℕ) := by positivity
    have hi : (↑(w%2):ℚ) ≤ 1 := by exact_mod_cast (show w%2 ≤ 1 by omega)
    rw [trunc,pow_succ]
    constructor <;> linarith

private theorem quadrant_bounds (w : ℕ) : quadrant w ≤ 4 ∧ -1 ≤ phaseLo w ∧ phaseHi w ≤ 1 := by
  have bits := trunc_range 10 (w/2)
  have lo : (0:ℚ) ≤ (w%2:ℕ) := by positivity
  have hi : (↑(w%2):ℚ) ≤ 1 := by exact_mod_cast (show w%2 ≤ 1 by omega)
  have wide : 0 < width ∧ width < 0.006 := by norm_num [width]
  have l : 0 ≤ leftEnd w := by unfold leftEnd; linarith
  have u : leftEnd w + width ≤ 1 := by unfold leftEnd width; linarith only [bits.2,hi]
  let q := 2*(2*leftEnd w + width)+1/2
  have qpos : 0 ≤ q := by dsimp [q]; linarith only [l,wide.1]
  have qlo : (quadrant w:ℚ) ≤ q := Nat.floor_le qpos
  have qhi : q < (quadrant w:ℚ) + 1 := Nat.lt_floor_add_one q
  have qual : (quadrant w:ℚ) < 5 := by dsimp [q] at qlo; linarith only [qlo,u,wide.1]
  have qualN : quadrant w < 5 := by exact_mod_cast qual
  refine ⟨by omega, ?_, ?_⟩
  · unfold phaseLo
    apply le_min <;> dsimp [q] at qlo <;> linarith only [qlo,wide.2]
  · unfold phaseHi
    apply max_le <;> dsimp [q] at qhi <;> linarith only [qhi,wide.2]

theorem local_bound (n : ℕ) : MahlerSharp.harmonic (13/10) n ≤ (localUpper (word 11 n):ℝ) := by
  let w := word 11 n
  obtain ⟨q,l,r⟩ := quadrant_bounds w
  let z := 2*Real.pi*half n-(quadrant w:ℝ)*Real.pi/2
  have ph := phase_bounds n
  have B := trig_bounds (phaseLo w) (phaseHi w) l r ph.1 ph.2
  change (cosLower _ _:ℝ) ≤ Real.cos z ∧ Real.cos z ≤ (cosUpper _ _:ℝ) ∧
    (sinLower _ _:ℝ) ≤ Real.sin z ∧ Real.sin z ≤ (sinUpper _ _:ℝ) at B
  have eq : 2*Real.pi*half n = z+(quadrant w:ℝ)*Real.pi/2 := by dsimp [z]; ring
  change MahlerSharp.harmonic (13/10) n ≤ (localUpper w:ℝ)
  unfold MahlerSharp.harmonic localUpper
  rw [eq]
  interval_cases k : quadrant w <;> dsimp only <;> push_cast
  · norm_num
    linarith only [B.2.1,B.2.2.2]
  · norm_num [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
    linarith only [B.2.1,B.2.2.1]
  · rw [show (2:ℝ)*Real.pi/2=Real.pi by ring,Real.cos_add_pi,Real.sin_add_pi]
    linarith only [B.1,B.2.2.1]
  · rw [show z+3*Real.pi/2=(z+Real.pi)+Real.pi/2 by ring]
    rw [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,Real.cos_add_pi,Real.sin_add_pi]
    linarith only [B.1,B.2.2.2]
  · rw [show (4:ℝ)*Real.pi/2=2*Real.pi by ring,Real.cos_add_two_pi,Real.sin_add_two_pi]
    linarith only [B.2.1,B.2.2.2]

theorem score_bound (N : ℕ) : 10000*MahlerSharp.total (13/10) N ≤
    ((∑ n ∈ range N, score (word 11 n):ℤ):ℝ) := by
  unfold MahlerSharp.total
  rw [mul_sum]
  push_cast
  apply sum_le_sum
  intro n _
  have h : (10000:ℚ)*localUpper (word 11 n) ≤ (score (word 11 n):ℚ) := Int.le_ceil _
  have j := (Rat.cast_le (K:=ℝ)).2 h
  push_cast at j
  linarith only [j,local_bound n]

#print axioms score_bound

end Antihydra.MahlerOptimalWord
