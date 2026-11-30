import proofs.Antihydra.MahlerOptimalWord

namespace Antihydra.MahlerFirstFailure

open Finset MahlerHarmonic MahlerOrbit MahlerQuarter
open private quadrant_bounds from proofs.Antihydra.MahlerOptimalWord

/-- A minorant for the same projection and cylinders as the upper score. -/
def lower (w : ℕ) : ℚ :=
  let l := phaseLo w
  let r := phaseHi w
  match quadrant w with
  | 0 => cosLower l r+13/10*sinLower l r
  | 1 => 13/10*cosLower l r-sinUpper l r
  | 2 => -cosUpper l r-13/10*sinUpper l r
  | 3 => sinLower l r-13/10*cosUpper l r
  | _ => cosLower l r+13/10*sinLower l r

def lowScore (w : ℕ) : ℤ := ⌊10000*lower w⌋

/-- The bound only uses containment in the specified cylinder, so also holds
    for any symbolic continuation satisfying the phase enclosure. -/
theorem lower_on_cell (w : ℕ) (x : ℝ)
    (ph : (phaseLo w:ℝ) ≤ 2*Real.pi*x-(quadrant w:ℝ)*Real.pi/2 ∧
      2*Real.pi*x-(quadrant w:ℝ)*Real.pi/2 ≤ (phaseHi w:ℝ)) :
    (lower w:ℝ) ≤ Real.cos (2*Real.pi*x)+13/10*Real.sin (2*Real.pi*x) := by
  let z := 2*Real.pi*x-(quadrant w:ℝ)*Real.pi/2
  obtain ⟨q,l,r⟩ := quadrant_bounds w
  have B := trig_bounds (phaseLo w) (phaseHi w) l r ph.1 ph.2
  change (cosLower _ _:ℝ) ≤ Real.cos z ∧ Real.cos z ≤ (cosUpper _ _:ℝ) ∧
    (sinLower _ _:ℝ) ≤ Real.sin z ∧ Real.sin z ≤ (sinUpper _ _:ℝ) at B
  have eq : 2*Real.pi*x=z+(quadrant w:ℝ)*Real.pi/2 := by dsimp [z]; ring
  unfold lower
  rw [eq]
  interval_cases h : quadrant w <;> dsimp only <;> push_cast
  · norm_num
    linarith only [B.1,B.2.2.1]
  · norm_num [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
    linarith only [B.1,B.2.2.2]
  · rw [show (2:ℝ)*Real.pi/2=Real.pi by ring,Real.cos_add_pi,Real.sin_add_pi]
    linarith only [B.2.1,B.2.2.2]
  · rw [show z+3*Real.pi/2=(z+Real.pi)+Real.pi/2 by ring]
    rw [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,Real.cos_add_pi,Real.sin_add_pi]
    linarith only [B.2.1,B.2.2.1]
  · rw [show (4:ℝ)*Real.pi/2=2*Real.pi by ring,Real.cos_add_two_pi,Real.sin_add_two_pi]
    linarith only [B.1,B.2.2.1]

theorem lower_seed (n : ℕ) :
    (lowScore (word 11 n):ℝ) ≤ 10000*MahlerSharp.harmonic (13/10) n := by
  have f : (lowScore (word 11 n):ℚ) ≤ 10000*lower (word 11 n) := Int.floor_le _
  have l := (Rat.cast_le (K:=ℝ)).2 f
  push_cast at l
  have c := lower_on_cell (word 11 n) (half n) (phase_bounds n)
  unfold MahlerSharp.harmonic
  linarith only [l,c]

/-- The six-digit balanced first-passage blocks are 100100, 101000 and 110000
    in chronological order and 9,5,3 in the little-endian representation. -/
def block (a : Fin 3) : ℕ := if a=0 then 9 else if a=1 then 5 else 3

def triple (a b c : Fin 3) := block a+64*block b+4096*block c

def sixCost (s : ℕ → ℤ) (v : ℕ) := ∑ j ∈ range 6, s ((v/2^j)%2048)

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Exhaustive interval certificates for all 27 triples and the high-scoring
    subalphabet 101000,110000. -/
theorem six_minima : ∀ a b c : Fin 3,
    33359 ≤ sixCost lowScore (triple a b c) ∧
    37445 ≤ sixCost MahlerOptimalWord.score (triple a b c) ∧
    ((a≠0 ∧ b≠0 ∧ c≠0) → 34194 ≤ sixCost lowScore (triple a b c)) := by
  decide +kernel

/-- The entries are twice the finite-horizon correction for a pair of blocks. -/
def blockPrice (a b : Fin 3) : ℤ :=
  let prices : Array ℤ := #[0,78,250,1341,1324,1244,2515,2170,1650]
  prices[3*a.val+b.val]!

private theorem block_edges : ∀ a b c : Fin 3,
    69233+blockPrice b c ≤ 2*sixCost lowScore (triple a b c)+blockPrice a b := by
  decide +kernel

private theorem block_price_range : ∀ a b : Fin 3, 0≤blockPrice a b ∧ blockPrice a b≤2515 := by
  decide +kernel

/-- The uniform asymptotic lower price from the rounded minorants is exact.
    Alternating 100100 with 101000 attains equality on its two edges. -/
theorem block_path (a : ℕ → Fin 3) (K : ℕ) :
    69233*(K:ℤ)+blockPrice (a K) (a (K+1)) ≤
      2*(∑i ∈ range K, sixCost lowScore (triple (a i) (a (i+1)) (a (i+2))))+
      blockPrice (a 0) (a 1) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have e := block_edges (a k) (a (k+1)) (a (k+2))
    rw [sum_range_succ,Nat.cast_succ,show k+1+1=k+2 by omega]
    omega

theorem block_price_tight :
    sixCost lowScore (triple 0 1 0)+sixCost lowScore (triple 1 0 1)=69233 := by decide +kernel

private theorem append_word (a b n : ℕ) :
    word (a+b) n=word a n+2^a*word b (n+a) := by
  induction a generalizing n with
  | zero => simp [word]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,word,ih,word,pow_succ]
    rw [show n+1+a=n+(a+1) by omega]
    ring

private theorem subword {n j : ℕ} (hj : j<6) :
    word 18 n/2^j%2048=word 11 (n+j) := by
  have first := append_word j (18-j) n
  rw [show j+(18-j)=18 by omega] at first
  have second := append_word 11 (18-j-11) (n+j)
  rw [show 11+(18-j-11)=18-j by omega] at second
  rw [first,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (word_lt j n),Nat.zero_add,second]
  exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (word_lt 11 _))

/-- A six-symbol block of the actual orbit earns this harmonic whenever the
    next two blocks also belong to the alphabet. -/
theorem block_harmonic (n : ℕ) (a b c : Fin 3) (h : word 18 n=triple a b c) :
    33359 ≤ 10000*(∑ j ∈ range 6, MahlerSharp.harmonic (13/10) (n+j)) := by
  have k := (six_minima a b c).1
  rw [←h,sixCost] at k
  have realK := Int.cast_le (R:=ℝ).mpr k
  push_cast at realK
  rw [mul_sum]
  apply realK.trans
  apply sum_le_sum
  intro j hj
  rw [subword (mem_range.mp hj)]
  exact lower_seed _

/-- K six-step blocks satisfying the cylinder matches have harmonic at least
    (69233 K - 2515)/20000, an asymptotic mean above 0.5769 per step. -/
theorem block_path_harmonic (n K : ℕ) (a : ℕ → Fin 3)
    (words : ∀i<K, word 18 (n+6*i)=triple (a i) (a (i+1)) (a (i+2))) :
    69233*(K:ℝ)-2515 ≤ 20000*(∑ i ∈ range K, ∑ j ∈ range 6,
      MahlerSharp.harmonic (13/10) (n+6*i+j)) := by
  have path := block_path a K
  have l := (block_price_range (a K) (a (K+1))).1
  have u := (block_price_range (a 0) (a 1)).2
  have priceFloor : 69233*(K:ℤ)-2515≤2*(∑i ∈ range K,
      sixCost lowScore (triple (a i) (a (i+1)) (a (i+2)))) := by omega
  have realFloor := Int.cast_le (R:=ℝ).mpr priceFloor
  unfold sixCost at realFloor
  push_cast at realFloor
  have term : (∑i ∈ range K, ∑j ∈ range 6,
      (lowScore (triple (a i) (a (i+1)) (a (i+2))/2^j%2048):ℝ)) ≤
      10000*(∑i ∈ range K, ∑j ∈ range 6, MahlerSharp.harmonic (13/10) (n+6*i+j)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_sum,←words i (mem_range.mp hi)]
    apply sum_le_sum
    intro j hj
    rw [subword (mem_range.mp hj)]
    exact lower_seed _
  linarith only [realFloor,term]

#print axioms block_path_harmonic
#print axioms block_price_tight
#print axioms lower_on_cell
#print axioms six_minima
#print axioms block_harmonic

end Antihydra.MahlerFirstFailure
