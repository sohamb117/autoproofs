import proofs.Antihydra.MahlerMarginalTables

namespace Antihydra.MahlerHeightMarginal

open Finset MahlerMarginalTables MahlerSeedScores MahlerHarmonic MahlerOptimalWord

/-- Sum of the short residue prices on the actual seed heights in [T,T+L). -/
def charge (k T L : ℕ) : ℤ := ∑ i ∈ range L, price k (height (T+i) 8)

/-- Eleven-bit scores on any actual interval are bounded by short residue prices
    and the change of the ten-bit endpoint potential. -/
theorem interval_score (k : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) (T L : ℕ) :
    (∑ i ∈ range L, score (word 11 (T+i))) + potential k (height T 8) ≤
      charge k T L + potential k (height (T+L) 8) := by
  induction L with
  | zero => simp [charge]
  | succ L ih =>
    have step := edge k hk (height (T+L) 8)
    rw [upper_spec,from_orbit] at step
    change _ ≤ price k (height (T+L) 8) + potential k (height (T+(L+1)) 8) at step
    simp only [charge, sum_range_succ] at ih ⊢
    omega

/-- A verified harmonic checkpoint can be restarted with the short prices.
    Only the two endpoint potentials remain on an arbitrary interval. -/
theorem interval_harmonic (k : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) (T L : ℕ) :
    10000*(MahlerSharp.total (13/10) (T+L) - MahlerSharp.total (13/10) T) ≤
      ((charge k T L + potential k (height (T+L) 8) - potential k (height T 8) : ℤ):ℝ) := by
  have split : MahlerSharp.total (13/10) (T+L) - MahlerSharp.total (13/10) T =
      ∑ i ∈ range L, MahlerSharp.harmonic (13/10) (T+i) := by
    unfold MahlerSharp.total
    rw [sum_range_add]; ring
  have projected : (∑ i ∈ range L, 10000*MahlerSharp.harmonic (13/10) (T+i)) ≤
      ((∑ i ∈ range L, score (word 11 (T+i)) : ℤ):ℝ) := by
    push_cast
    apply sum_le_sum
    intro i _
    have h : (10000:ℚ)*localUpper (word 11 (T+i)) ≤ (score (word 11 (T+i)):ℚ) := Int.le_ceil _
    have bound := (Rat.cast_le (K:=ℝ)).2 h
    push_cast at bound
    linarith only [bound,local_bound (T+i)]
  rw [split,mul_sum]
  apply projected.trans
  have b := interval_score k hk T L
  exact_mod_cast (show (∑ i ∈ range L, score (word 11 (T+i))) ≤
    charge k T L + potential k (height (T+L) 8) - potential k (height T 8) by omega)

/-- The short marginal controls the projected first harmonic from seed eight. -/
theorem harmonic (k : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) (N : ℕ) :
    10000*MahlerSharp.total (13/10) N ≤
      ((charge k 0 N + potential k (height N 8) - potential k 8 : ℤ):ℝ) := by
  simpa [MahlerSharp.total,height] using interval_harmonic k hk 0 N

/-- An integer inequality on the short residue marginal suffices for safety at N. -/
theorem safe (k : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) (N : ℕ)
    (bound : charge k 0 N + potential k (height N 8) - potential k 8 ≤ 5390*(N:ℤ)-22520) :
    N ≤ 3*evens N := by
  have realBound := Int.cast_le (R:=ℝ).mpr bound
  push_cast at realBound
  have g := harmonic k hk N
  push_cast at g
  apply MahlerSharp.safe_of_projection
  linarith only [g,realBound]

/-- At any endpoint with first-failure credit, its short marginal must exceed
    this stronger lower bound with the actual endpoint correction. -/
theorem first_failure (k : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) (N : ℕ) (fail : N=3*evens N+1) :
    5390*(N:ℤ)-17910 < charge k 0 N + potential k (height N 8) - potential k 8 := by
  have g := harmonic k hk N
  have low := MahlerSharp.first_failure N fail
  apply (Int.cast_lt (R:=ℝ)).mp
  push_cast at g ⊢
  linarith only [g,low]

/-- Number of genuine visits to residue r modulo 2^k in [T,T+L). -/
def visits (k T L r : ℕ) : ℕ :=
  ((range L).filter (fun i => height (T+i) 8 % 2^k = r)).card

theorem histogram (k : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) (T L : ℕ) :
    charge k T L = ∑ r ∈ range (2^k), (visits k T L r:ℤ)*price k r := by
  let cls (i : ℕ) := height (T+i) 8 % 2^k
  have maps (i : ℕ) (_ : i∈range L) : cls i ∈ range (2^k) :=
    mem_range.mpr (Nat.mod_lt _ (by positivity))
  have sum := sum_fiberwise_of_maps_to' maps (price k)
  simp only [sum_const,nsmul_eq_mul] at sum
  change _ = ∑ r ∈ range (2^k), ((((range L).filter (fun i => cls i = r)).card:ℕ):ℤ)*price k r
  rw [sum]
  unfold charge
  exact sum_congr rfl (fun i _ => (price_mod k hk _).symm)

/-- Uniform baseline removed from the observed short-residue histogram.
    All quantities are exact integers, so no division by the sample length is needed. -/
theorem centered (k : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) (T L : ℕ) :
    (2:ℤ)^k * charge k T L =
      (L:ℤ)*(∑ r ∈ range (2^k), price k r) +
        ∑ r ∈ range (2^k), ((2:ℤ)^k*visits k T L r-L)*price k r := by
  rw [histogram k hk T L, mul_sum, mul_sum]
  simp_rw [sub_mul]
  rw [sum_sub_distrib]
  simp only [mul_assoc]
  omega

theorem visit_total (k T L : ℕ) :
    ∑ r ∈ range (2^k), (visits k T L r:ℤ) = L := by
  have maps (i : ℕ) (_ : i ∈ range L) :
      height (T+i) 8 % 2^k ∈ range (2^k) :=
    mem_range.mpr (Nat.mod_lt _ (by positivity))
  have fibers := card_eq_sum_card_fiberwise maps
  rw [card_range] at fibers
  exact_mod_cast fibers.symm

/-- Difference of the visit counts for two lifts of the same low residue. -/
def imbalance (k T L r : ℕ) : ℤ :=
  (visits k T L r:ℤ) - visits k T L (r+2^(k-1))

/-- The short prices only test the highest sampled bit conditional on the
    lower bits. The total visits to each lower-bit residue are unrestricted. -/
theorem paired (k : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) (T L : ℕ) :
    charge k T L = center k*L + ∑ r ∈ range (2^(k-1)), imbalance k T L r*amplitude k r := by
  let d := 2^(k-1)
  let c (r : ℕ) : ℤ := visits k T L r
  have modulus : 2^k=d+d := by rcases hk with rfl|rfl|rfl <;> decide
  have mass := visit_total k T L
  change (∑ r ∈ range (2^k), c r) = L at mass
  rw [modulus,sum_range_add,←sum_add_distrib] at mass
  calc
    charge k T L = ∑ r ∈ range d, (c r*price k r+c (d+r)*price k (d+r)) := by
      rw [histogram k hk T L,modulus,sum_range_add,←sum_add_distrib]
    _ = ∑ r ∈ range d, (center k*(c r+c (d+r))+imbalance k T L r*amplitude k r) := by
      apply sum_congr rfl
      intro r hr
      obtain ⟨one,two⟩ := price_split k r hk (mem_range.mp hr)
      change c r*price k r+c (d+r)*price k (d+r) =
        center k*(c r+c (d+r))+(c r-c (r+d))*amplitude k r
      rw [Nat.add_comm d r,one,two]
      ring
    _ = _ := by rw [sum_add_distrib,←mul_sum,mass]

/-- Total absolute imbalance among opposite residue pairs. -/
def variation (k T L : ℕ) : ℤ := ∑ r ∈ range (2^(k-1)), |imbalance k T L r|

/-- Absolute imbalances suffice even if their signs agree with the worst-priced
    direction in every lower-residue class. -/
theorem charge_cap (k : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) (T L : ℕ) :
    charge k T L ≤ center k*L + variation k T L*(osc k:ℤ) := by
  rw [paired k hk T L, variation,sum_mul]
  apply add_le_add_left
  apply sum_le_sum
  intro r hr
  calc
    _ ≤ |imbalance k T L r*amplitude k r| := le_abs_self _
    _ = |imbalance k T L r| * |amplitude k r|  := abs_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (amplitude_bound k r hk (mem_range.mp hr)) (abs_nonneg _)

/-- A sufficient integer imbalance budget for an arbitrary genuine prefix. -/
theorem safe_of_variation (k : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) (N : ℕ)
    (budget : variation k 0 N*(osc k:ℤ) + (maxPotential k:ℤ) - seedPotential k + 22520 ≤
      (5390-center k)*N) : N ≤ 3*evens N := by
  apply safe k hk N
  have h := charge_cap k hk 0 N
  have e := potential_le k (height N 8) hk
  rw [potential_seed k hk]
  rw [sub_mul] at budget
  omega

/-- Every genuine first-failure endpoint requires a quantified highest-bit bias. -/
theorem first_failure_bias (k : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) (N : ℕ) (fail : N=3*evens N+1) :
    (5390-center k)*N - 17910 - (maxPotential k:ℤ) + seedPotential k <
      variation k 0 N*(osc k:ℤ) := by
  have g := first_failure k hk N fail
  have o := charge_cap k hk 0 N
  have h := potential_le k (height N 8) hk
  rw [potential_seed k hk] at g
  rw [sub_mul]
  omega

/-- Number of successful predictions obtained by choosing, for each lower
    residue, the more frequent of the two possible highest bits. -/
def bestHits (k T L : ℕ) : ℕ :=
  ∑ r ∈ range (2^(k-1)), max (visits k T L r) (visits k T L (r+2^(k-1)))

theorem best_prediction (k : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) (T L : ℕ) :
    2*(bestHits k T L:ℤ) = L+variation k T L := by
  let d := 2^(k-1)
  let c (r : ℕ) : ℤ := visits k T L r
  have modulus : 2^k=d+d := by rcases hk with rfl|rfl|rfl <;> decide
  have mass := visit_total k T L
  change (∑ r ∈ range (2^k), c r) = L at mass
  rw [modulus,sum_range_add,←sum_add_distrib] at mass
  rw [←mass,variation,←sum_add_distrib,bestHits,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro r _
  change 2*(max (visits k T L r) (visits k T L (r+d)):ℕ) =
    (visits k T L r:ℤ)+visits k T L (d+r)+|(visits k T L r:ℤ)-visits k T L (r+d)|
  rw [Nat.add_comm d r]
  by_cases h : visits k T L r ≤ visits k T L (r+d)
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    omega
  · have hh : visits k T L (r+d) ≤ visits k T L r := Nat.le_of_not_ge h
    rw [max_eq_left hh,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hh))]
    omega

/-- Concrete seventh-bit tests. Both constants retain the seed's initial
    potential and a uniform bound on the terminal potential. -/
theorem seventh_bit (N : ℕ) :
    (7144 * variation 7 0 N + 23552 ≤ 363*(N:ℤ) → N ≤ 3*evens N) ∧
    (N=3*evens N+1 → 363*(N:ℤ)-18942 < 7144 * variation 7 0 N) := by
  have coefficients : center 7=5027 ∧ osc 7=7144 ∧
      (maxPotential 7:ℤ)-seedPotential 7=1032 := by decide +kernel
  rcases coefficients with ⟨mean,amplitudeSize,adjust⟩
  have ok : 7=5 ∨ 7=6 ∨ 7=7 := Or.inr (Or.inr rfl)
  constructor
  · intro budget
    apply safe_of_variation 7 ok N
    rw [mean, amplitudeSize]
    omega
  · intro fail
    have h := first_failure_bias 7 ok N fail
    rw [mean, amplitudeSize] at h
    omega

#print axioms seventh_bit
#print axioms first_failure_bias
#print axioms best_prediction
#print axioms paired
#print axioms charge_cap
#print axioms safe_of_variation
#print axioms interval_harmonic
#print axioms interval_score
#print axioms harmonic
#print axioms safe
#print axioms first_failure
#print axioms histogram
#print axioms centered

end Antihydra.MahlerHeightMarginal
