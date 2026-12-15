import proofs.Antihydra.AcceleratedReturn
import proofs.Antihydra.OrbitWindow

namespace Antihydra.AcceleratedOrbit

open AcceleratedReturn Finset
open private height_floor from proofs.Antihydra.Proof

/-- Successive odd values of the shifted seed-8 orbit. -/
def oddValue : ℕ → ℕ
  | 0 => 7
  | k+1 => ret (oddValue k)

def gap (k : ℕ) := depth (oddValue k)

/-- Elapsed ordinary rounds at the start of the k-th return block. -/
def elapsed (k : ℕ) := ∑ i ∈ range k, gap i

@[simp] theorem elapsed_zero : elapsed 0 = 0 := rfl
theorem elapsed_succ (k : ℕ) : elapsed (k+1)=elapsed k+gap k := sum_range_succ _ _

theorem value_odd (k : ℕ) : oddValue k % 2 = 1 := by
  cases k with
  | zero => decide
  | succ k => exact ret_odd _

theorem gap_pos (k : ℕ) : 0 < gap k := depth_pos (value_odd k)

theorem index_le_elapsed (k : ℕ) : k ≤ elapsed k := by
  induction k with
  | zero => simp
  | succ k ih => rw [elapsed_succ]; have := gap_pos k; omega

private theorem shifted (n : ℕ) : Z^[n] 7 + 1 = height n 8 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',height,←ih]
    unfold Z
    omega

theorem at_return (k : ℕ) : Z^[elapsed k] 7 = oddValue k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [elapsed_succ,Nat.add_comm,Function.iterate_add_apply,ih]
    exact iterate_depth (value_odd k)

theorem actual_value (k : ℕ) : height (elapsed k) 8 = oddValue k+1 := by
  rw [←shifted,at_return]

private theorem start_even (k : ℕ) : height (elapsed k) 8 % 2 = 0 := by
  rw [actual_value]
  have := value_odd k
  omega

private theorem interior_odd {k j : ℕ} (pos : 0 < j) (small : j < gap k) :
    height (elapsed k+j) 8 % 2 = 1 := by
  rw [←shifted,Nat.add_comm (elapsed k),Function.iterate_add_apply,at_return]
  have h := iterate_even (value_odd k) pos small
  omega

/-- After the first round, the count stays constant until the next return. -/
theorem block_count (k j : ℕ) (hj : j ≤ gap k) :
    evens (elapsed k+j) = evens (elapsed k)+min j 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [←Nat.add_assoc,evens,ih (by omega)]
    by_cases h : j=0
    · simp [h,start_even]
    · have parity := interior_odd (k:=k) (j:=j) (by omega) (by omega)
      simp [parity,show 1 ≤ j by omega]

theorem evens_at_return (k : ℕ) : evens (elapsed k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [elapsed_succ,block_count k (gap k) le_rfl,ih,Nat.min_eq_right (gap_pos k)]

theorem credit_at_return (k : ℕ) :
    credit (elapsed k) 8 = 3*(k:ℤ) - (elapsed k:ℤ) := by
  rw [credit_eq_evens,evens_at_return]

/-- The seed-8 nonhalting condition is equivalent to a bound on every
    initial sum of the accelerated valuations. -/
theorem safe_iff_return_budget :
    (∀ n, ¬haltedBy n 8) ↔ ∀ k, elapsed k ≤ 3*k := by
  rw [seed8_safe_iff_density]
  constructor
  · intro safe k
    simpa only [evens_at_return] using safe (elapsed k)
  · intro budget
    have through (k : ℕ) : ∀ n ≤ elapsed k, n ≤ 3*evens n := by
      induction k with
      | zero =>
        intro n hn
        have hzero : n=0 := by simpa using hn
        simp [hzero]
      | succ k ih =>
        intro n hn
        by_cases early : n ≤ elapsed k
        · exact ih n early
        · let j := n-elapsed k
          have e : elapsed k+j = n := by dsimp [j]; omega
          have jpos : 0 < j := by dsimp [j]; omega
          have js : j ≤ gap k := by rw [elapsed_succ] at hn; omega
          have count := block_count k j js
          rw [e,evens_at_return,Nat.min_eq_right jpos] at count
          rw [count]
          exact hn.trans (budget (k+1))
    exact fun n => through n n (index_le_elapsed n)

/-- The same cumulative cost is visible in the ternary valuations of the
    successive odd return heights. -/
theorem sum_ternary (k : ℕ) :
    k + (∑ i ∈ range k, padicValNat 3 (oddValue (i+1))) = elapsed k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,elapsed_succ]
    have hv : padicValNat 3 (oddValue (k+1)) = gap k-1 := ret_valuation _
    have hp := gap_pos k
    omega

theorem safe_iff_ternary_budget :
    (∀ n, ¬haltedBy n 8) ↔ ∀ k, (∑ i ∈ range k, padicValNat 3 (oddValue (i+1))) ≤ 2*k := by
  rw [safe_iff_return_budget]
  constructor <;> intro h k <;> have := h k <;> have := sum_ternary k <;> omega

/-- A block crossing the budget reaches credit -1 at this exact ordinary
    time, even when the odd return itself occurs later in the block. -/
theorem deficit_in_block {k : ℕ} (before : elapsed k ≤ 3*k)
    (after : 3*(k+1) < elapsed (k+1)) :
    credit (3*(k+1)+1) 8 = -1 := by
  let j := 3*(k+1)+1-elapsed k
  have e : elapsed k+j = 3*(k+1)+1 := by dsimp [j]; omega
  have jp : 0 < j := by dsimp [j]; omega
  have js : j ≤ gap k := by rw [elapsed_succ] at after; dsimp [j]; omega
  have h := block_count k j js
  rw [e,evens_at_return,Nat.min_eq_right jp] at h
  rw [credit_eq_evens,h]
  omega

#print axioms safe_iff_return_budget
#print axioms safe_iff_ternary_budget
#print axioms deficit_in_block

end Antihydra.AcceleratedOrbit
