import proofs.Antihydra.MahlerFejer

namespace Antihydra.MahlerHarmonic

open Finset MahlerOrbit MahlerQuarter
open private bit_real from proofs.Antihydra.MahlerQuarter

def word : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1,n => evenBit n+2*word k (n+1)

theorem word_lt (k n : ℕ) : word k n < 2^k := by
  induction k generalizing n with
  | zero => simp [word]
  | succ k ih =>
    rw [word,pow_succ]
    have b := bit_cases n
    have h := ih (n+1)
    omega

theorem word_mod (k n : ℕ) : word (k+1) n % 2^k = word k n := by
  induction k generalizing n with
  | zero => exact Nat.mod_one _
  | succ k ih =>
    have b := bit_cases n
    have v := ih (n+1)
    have m := Nat.mod_add_div (word (k+1) (n+1)) (2^k)
    have eq : word (k+2) n = word (k+1) n + 2^(k+1)*(word (k+1) (n+1)/2^k) := by
      change evenBit n+2*word (k+1) (n+1) = evenBit n+2*word k (n+1) + _
      rw [←v,pow_succ]
      nlinarith only [m]
    rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (word_lt _ _)]

def trunc : ℕ → ℕ → ℚ
  | 0,_ => 0
  | k+1,w => ((w % 2 : ℕ) + 2*trunc k (w/2))/3

theorem word_halves (k n : ℕ) :
    word (k+1) n%2=evenBit n ∧ word (k+1) n/2=word k (n+1) := by
  have b := bit_cases n
  simp only [word]
  omega

theorem trunc_bounds (k n : ℕ) :
    (trunc k (word k n):ℝ) ≤ f n ∧
      f n ≤ (trunc k (word k n):ℝ) + (2/3:ℝ)^k := by
  induction k generalizing n with
  | zero => simpa [trunc] using And.intro (f_bounds n).1.le (f_bounds n).2.le
  | succ k ih =>
    have s := word_halves k n
    have i := ih (n+1)
    have d := bit_real n
    simp only [trunc,s.1,s.2,pow_succ]
    push_cast
    constructor <;> linarith [i.1,i.2]

def leftEnd (w : ℕ) : ℚ := (2*(w%2:ℕ)+trunc 10 (w/2))/3

def width : ℚ := (2/3:ℚ)^10/3

theorem half_bounds (n : ℕ) :
    (leftEnd (word 11 n):ℝ) ≤ half n ∧ half n ≤ (leftEnd (word 11 n):ℝ) + width := by
  have s := word_halves 10 n
  have i := trunc_bounds 10 (n+1)
  have d := half_digits n
  unfold leftEnd width
  rw [s.1,s.2]
  push_cast
  constructor <;> linarith [i.1,i.2]

def quadrant (w : ℕ) : ℕ := ⌊2*(2*leftEnd w + width)+1/2⌋₊

def phaseLo (w : ℕ) : ℚ :=
  let u := 2*leftEnd w-(quadrant w : ℚ)/2
  min (3.1415*u) (3.1416*u)

def phaseHi (w : ℕ) : ℚ :=
  let u := 2*(leftEnd w+width)-(quadrant w : ℚ)/2
  max (3.1415*u) (3.1416*u)

theorem phase_bounds (n : ℕ) :
    let w := word 11 n
    let z := 2*Real.pi*half n-(quadrant w:ℝ)*Real.pi/2
    (phaseLo w : ℝ) ≤ z ∧ z ≤ (phaseHi w : ℝ) := by
  dsimp only
  let w := word 11 n
  have h := half_bounds n
  change (leftEnd w:ℝ) ≤ half n ∧ half n ≤ (leftEnd w:ℝ)+width at h
  let u := 2*(leftEnd w:ℝ)-(quadrant w:ℝ)/2
  let v := 2*((leftEnd w:ℝ)+width)-(quadrant w:ℝ)/2
  have pl := Real.pi_gt_d4.le
  have pr := Real.pi_lt_d4.le
  have l : min (3.1415*u) (3.1416*u) ≤ Real.pi*u := by
    rcases le_total 0 u with a|a
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right pl a)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right pr a)
  have r : Real.pi*v ≤ max (3.1415*v) (3.1416*v) := by
    rcases le_total 0 v with a|a
    · exact (mul_le_mul_of_nonneg_right pr a).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right pl a).trans (le_max_left _ _)
  have le := mul_le_mul_of_nonneg_left h.1 Real.pi_pos.le
  have ge := mul_le_mul_of_nonneg_left h.2 Real.pi_pos.le
  change ((phaseLo w:ℝ) ≤ _ ∧ _ ≤ (phaseHi w:ℝ))
  unfold phaseLo phaseHi
  push_cast
  dsimp only [u,v] at l r
  constructor <;> linarith

def radius (l r : ℚ) := max (-l) r
def distance (l r : ℚ) := max (max l (-r)) 0
def error (l r : ℚ) := 5*(radius l r)^4/96
def cosLower (l r : ℚ) := 1-(radius l r)^2/2
def cosUpper (l r : ℚ) := 1-(distance l r)^2/2+error l r
def sinLower (l r : ℚ) := l-l^3/6-error l r
def sinUpper (l r : ℚ) := r-r^3/6+error l r

private theorem cubic_mono {l r : ℝ} (a : -1≤l) (b : l≤r) (c : r≤1) :
    l-l^3/6 ≤ r-r^3/6 := by
  have l2 : l^2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0≤1-l) (by linarith : 0≤1+l)]
  have r2 : r^2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0≤1-r) (by linarith : 0≤1+r)]
  have t : 0 ≤ 6-(r^2+r*l+l^2) := by nlinarith [sq_nonneg (r-l)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr b) t]

theorem trig_bounds (l r : ℚ) {z : ℝ} (al : -1≤l) (ar : r≤1)
    (hl : (l:ℝ)≤z) (hr : z≤(r:ℝ)) :
    (cosLower l r:ℝ)≤Real.cos z ∧ Real.cos z≤(cosUpper l r:ℝ) ∧
    (sinLower l r:ℝ)≤Real.sin z ∧ Real.sin z≤(sinUpper l r:ℝ) := by
  have a : (-1:ℝ)≤l := by exact_mod_cast al
  have b : (r:ℝ)≤1 := by exact_mod_cast ar
  have az : |z| ≤ 1 := abs_le.mpr ⟨a.trans hl,hr.trans b⟩
  let R := (radius l r:ℝ)
  let D := (distance l r:ℝ)
  have hi : |z| ≤ R := by
    dsimp [R,radius]
    push_cast
    exact abs_le.mpr ⟨by linarith [le_max_left (-(l:ℝ)) (r:ℝ)], hr.trans (le_max_right _ _)⟩
  have lo : D ≤ |z| := by
    dsimp [D,distance]
    push_cast
    exact max_le (max_le (hl.trans (le_abs_self _)) (by linarith [neg_le_abs z])) (abs_nonneg _)
  have nz : 0 ≤ D := by dsimp [D,distance]; positivity
  have sup := pow_le_pow_left₀ (abs_nonneg z) hi 4
  have hi2 := pow_le_pow_left₀ (abs_nonneg z) hi 2
  have lo2 := pow_le_pow_left₀ nz lo 2
  rw [sq_abs] at hi2 lo2
  have cc := Real.cos_bound az
  have ss := Real.sin_bound az
  have cl := Real.one_sub_sq_div_two_le_cos (x:=z)
  have sl := cubic_mono a hl (hr.trans b)
  have sr := cubic_mono (a.trans hl) hr b
  have cc' := (abs_le.mp cc).2
  have ss' := abs_le.mp ss
  unfold cosLower cosUpper sinLower sinUpper error
  push_cast
  dsimp only [R,D] at sup hi2 lo2
  exact ⟨by linarith,by linarith,by linarith [ss'.1], by linarith [ss'.2]⟩

end Antihydra.MahlerHarmonic
