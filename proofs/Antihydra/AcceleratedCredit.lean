import proofs.Antihydra.AcceleratedOrbit
import proofs.Antihydra.AcceleratedRepeats
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Antihydra.AcceleratedCredit

open AcceleratedOrbit Finset
open private height_floor from proofs.Antihydra.Proof

/-- The ternary valuation of one integer counts the total nonreturn rounds
    in the first k return blocks. -/
def returnProduct (k : ℕ) := ∏ i ∈ range k, oddValue (i+1)

theorem product_pos (k : ℕ) : 0 < returnProduct k :=
  Finset.prod_pos (fun i _ => AcceleratedReturn.ret_pos (oddValue i))

theorem product_cost (k : ℕ) :
    padicValNat 3 (returnProduct k) = ∑ i ∈ range k, padicValNat 3 (oddValue (i+1)) := by
  induction k with
  | zero => simp [returnProduct]
  | succ k ih =>
    rw [returnProduct,prod_range_succ,sum_range_succ]
    change padicValNat 3 (returnProduct k * oddValue (k+1)) = _
    have nz : oddValue (k+1) ≠ 0 := (AcceleratedReturn.ret_pos (oddValue k)).ne'
    rw [padicValNat.mul (product_pos k).ne' nz,ih]

theorem safe_iff_product :
    (∀ n, ¬haltedBy n 8) ↔ ∀ k, padicValNat 3 (returnProduct k) ≤ 2*k := by
  simpa only [product_cost] using safe_iff_ternary_budget

/-- The integer band separating a return inside the target budget from a
    return after it. All bounds are unrounded rational comparisons. -/
theorem return_band (k : ℕ) :
    7*3^(elapsed k) ≤ 2^(elapsed k)*oddValue k ∧
    2^(elapsed k)*oddValue k < 8*3^(elapsed k) := by
  have h := OrbitWindow.scaled_bounds (elapsed k)
  have e : OrbitWindow.scaled (elapsed k) = 2^(elapsed k)*oddValue k := by
    rw [OrbitWindow.scaled,actual_value,Nat.add_sub_cancel]
  rw [e] at h
  have z : 0 < 2^(elapsed k) := by positivity
  omega

/-- The condition on accumulated valuation is exactly a geometric growth
    threshold for the odd-return sequence. -/
theorem budget_iff_growth (k : ℕ) :
    elapsed k ≤ 3*k ↔ 8^k*oddValue k < 8*27^k := by
  let t := elapsed k
  have h := return_band k
  change 7*3^t ≤ 2^t*oddValue k ∧ 2^t*oddValue k < 8*3^t at h
  have two : (2:ℕ)^(3*k)=8^k := by rw [pow_mul]; norm_num
  have three : (3:ℕ)^(3*k)=27^k := by rw [pow_mul]; norm_num
  rw [←two,←three]
  change t ≤ 3*k ↔ _
  constructor
  · intro le
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
    rw [hd,pow_add,pow_add]
    calc
      2^t*2^d*oddValue k = (2^t*oddValue k)*2^d := by ring
      _ < (8*3^t)*2^d := Nat.mul_lt_mul_of_pos_right h.2 (by positivity)
      _ ≤ 8*(3^t*3^d) := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (8*3^t) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d)
  · intro small
    by_contra! exceed
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 3*k+1 ≤ t by omega)
    rw [hd,pow_add 3,pow_add 2,pow_succ 3,pow_succ 2] at h
    have hp := Nat.mul_le_mul_left (3^(3*k)*21) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d)
    have hs := Nat.mul_lt_mul_of_pos_right small (by positivity : 0 < 2*2^d)
    nlinarith only [h.1,hp,hs,show 0 < 3^(3*k)*2^d by positivity]

/-- A count-producing sufficient condition can be checked at spaced return
    indices. Earlier ternary factors persist in all later products. -/
theorem safe_of_checkpoints (B : ℕ) (initial : ∀ k < B, elapsed k ≤ 3*k)
    (check : ∀ k ≥ B, ∃ j ≥ k, padicValNat 3 (returnProduct j) ≤ 2*k) :
    ∀ n, ¬haltedBy n 8 := by
  apply safe_iff_return_budget.mpr
  intro k
  by_cases early : k < B
  · exact initial k early
  obtain ⟨j,hj,bound⟩ := check k (by omega)
  rw [product_cost] at bound
  have sub := Finset.sum_le_sum_of_subset (f:=fun i => padicValNat 3 (oddValue (i+1)))
    (Finset.range_mono hj)
  have short : (∑ i ∈ range k, padicValNat 3 (oddValue (i+1))) ≤ 2*k := sub.trans bound
  have h := sum_ternary k
  omega

/-- A concrete geometric grid of two product checks per doubling suffices.
    This is a conditional target, with both future bounds explicit. -/
theorem safe_of_geometric_checks (j₀ : ℕ)
    (initial : ∀ k ≤ 2*2^j₀, elapsed k ≤ 3*k)
    (left : ∀ j ≥ j₀, padicValNat 3 (returnProduct (3*2^j)) ≤ 4*2^j)
    (right : ∀ j ≥ j₀, padicValNat 3 (returnProduct (4*2^j)) ≤ 6*2^j) :
    ∀ n, ¬haltedBy n 8 := by
  apply safe_of_checkpoints (2*2^j₀) (fun k hk => initial k hk.le)
  intro k hk
  let j := Nat.log 2 (k/2)
  have p : 0 < 2^j₀ := by positivity
  have nz : k/2 ≠ 0 := by omega
  have jlo : j₀ ≤ j := Nat.le_log_of_pow_le (by decide) (by omega)
  have low := Nat.pow_log_le_self 2 nz
  have high := Nat.lt_pow_succ_log_self (by decide : 1<2) (k/2)
  change 2^j ≤ k/2 at low
  change k/2 < 2^(j+1) at high
  rw [pow_succ] at high
  by_cases front : k ≤ 3*2^j
  · exact ⟨3*2^j,front,(left j jlo).trans (by omega)⟩
  · exact ⟨4*2^j,by omega,(right j jlo).trans (by omega)⟩

/-- At a safe return, its exact credit determines a single dyadic divisibility
    test for whether this next block crosses the budget. -/
theorem next_crossing_iff {k : ℕ} (safe : elapsed k ≤ 3*k) :
    3*(k+1) < elapsed (k+1) ↔ 2^(3*k-elapsed k+4) ∣ 3*oddValue k+1 := by
  rw [elapsed_succ,padicValNat_dvd_iff_le (p:=2) (by omega : 3*oddValue k+1 ≠ 0)]
  change 3*(k+1) < elapsed k + gap k ↔ 3*k-elapsed k+4 ≤ gap k
  omega

/-- Strict size already prevents the indicated failure when available credit
    is large relative to the actual odd starting value. -/
theorem next_safe_of_size {k : ℕ} (safe : elapsed k ≤ 3*k)
    (small : 3*oddValue k+1 < 2^(3*k-elapsed k+4)) : elapsed (k+1) ≤ 3*(k+1) := by
  by_contra! h
  exact (Nat.not_le.mpr small) (Nat.le_of_dvd (by omega) ((next_crossing_iff safe).mp h))

/-- A finite record of excess depths determines the elapsed time on the actual orbit. -/
theorem elapsed_record (w : List ℕ) (k : ℕ) (h : AcceleratedRepeats.returns w (oddValue k)) :
    elapsed (k+w.length) = elapsed k + (w.map (·+1)).sum := by
  induction w generalizing k with
  | nil => simp
  | cons b w ih =>
    obtain ⟨hd,ht⟩ := h
    have rec := ih (k+1) ht
    rw [elapsed_succ] at rec
    change gap k = b+1 at hd
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    rw [show k+(w.length+1) = k+1+w.length by omega,rec,hd]
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- A dyadic bound at mean exactly two already fails on the actual orbit. -/
theorem elapsed_sixty_four : elapsed 64 = 130 := by
  let w : List ℕ := [0,0,1,0,0,1,1,3,0,0,2,1,1,1,0,2,2,0,0,5,5,0,0,0,0,0,0,2,1,1,2,0,
    0,2,2,0,1,2,0,0,3,1,0,0,2,1,3,1,0,0,1,3,0,3,0,2,0,0,6,0,1,0,0,1]
  have record := (AcceleratedRepeats.follows_encode w 7 (by decide)).mp
    ((AcceleratedRepeats.follows_iff_dvd _ 7 (by decide)).mpr (by decide))
  exact elapsed_record w 0 record

#print axioms next_crossing_iff
#print axioms next_safe_of_size
#print axioms safe_of_geometric_checks
#print axioms elapsed_sixty_four
#print axioms budget_iff_growth
#print axioms safe_iff_product
#print axioms safe_of_checkpoints

end Antihydra.AcceleratedCredit
