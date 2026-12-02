import proofs.Antihydra.SeedMillion
import proofs.Antihydra.SparseBlockResidues
import Mathlib.Data.Nat.Log

namespace Antihydra.SparseBlockSurvival

open private add_steps from proofs.Antihydra.PrefixCertificate

private theorem credit_floor (n x : ℕ) : -(n:ℤ) ≤ credit n x := by
  rw [SparseBlockResidues.credit_count]
  omega

/-- Whether the next 1024 rounds contain at most 384 even heights. -/
def sparse (x : ℕ) : Prop := credit 1024 x ≤ 128

instance (x : ℕ) : Decidable (sparse x) := inferInstanceAs (Decidable (_ ≤ _))

theorem sparse_residue (x : ℕ) : sparse x ↔ sparse (x % 2^1024) := by
  unfold sparse
  have h := (lift 1024 (x%2^1024) (x/2^1024)).2
  rw [Nat.mod_add_div] at h
  rw [h]

/-- Count disjoint sparse blocks along the genuine orbit, starting at t. -/
def visits (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => visits t q + if sparse (height (t+1024*q) 8) then 1 else 0

theorem block_credit (t q : ℕ) :
    credit t 8 + 131*(q:ℤ)-1155*(visits t q:ℤ) ≤ credit (t+1024*q) 8 := by
  induction q with
  | zero => simp [visits]
  | succ q ih =>
    rw [show t+1024*(q+1) = (t+1024*q)+1024 by omega,(add_steps _ _ _).2,visits]
    by_cases h : sparse (height (t+1024*q) 8)
    · rw [if_pos h]
      have floor := credit_floor 1024 (height (t+1024*q) 8)
      omega
    · rw [if_neg h]
      have eq := SparseBlockResidues.credit_count 1024 (height (t+1024*q) 8)
      change ¬credit 1024 (height (t+1024*q) 8) ≤ 128 at h
      omega

theorem failure_budget (T a q r : ℕ)
    (bad : credit (T+a+1024*q+r) 8 < 0) :
    credit T 8 + 131*(q:ℤ)+1 ≤ 1155*(visits (T+a) q:ℤ) + a + r := by
  have left := (add_steps T a 8).2
  have right := (add_steps (T+a+1024*q) r 8).2
  have lo := credit_floor a (height T 8)
  have hi := credit_floor r (height (T+a+1024*q) 8)
  have core := block_credit (T+a) q
  omega

/-- All 1024 alignments witness an excess of visits in the same failing
prefix. Both the initial balance and its prefix safety are kernel-checked. -/
theorem all_phases (halt : ∃ n, haltedBy n 8) :
    ∃ N, credit N 8 < 0 ∧ ∀ a < 1024, ∃ q r : ℕ,
      r < 1024 ∧ N = 1048576+a+1024*q+r ∧
      131*q+520539 ≤ 1155*visits (1048576+a) q := by
  obtain ⟨_,N,_,bad⟩ := halt
  have safe := SeedMillion.summary.1
  have bank := SeedMillion.summary.2
  have after : 1048576 ≤ N := by
    by_contra! early
    exact safe ⟨N,early.le,bad⟩
  refine ⟨N,bad,?_⟩
  intro a ha
  have lo := credit_floor (N-1048576) (height 1048576 8)
  have eq := (add_steps 1048576 (N-1048576) 8).2
  rw [Nat.add_sub_of_le after] at eq
  have reach : 1048576+a ≤ N := by omega
  let d := N-(1048576+a)
  let q := d/1024
  let r := d%1024
  have hr : r < 1024 := Nat.mod_lt _ (by decide)
  have dec : N = 1048576+a+1024*q+r := by
    have split := Nat.mod_add_div d 1024
    dsimp [q,r,d] at *
    omega
  have fail := failure_budget 1048576 a q r (dec ▸ bad)
  exact ⟨q,r,hr,dec,by omega⟩

theorem nonhalting_of_phase {a : ℕ} (ha : a<1024)
    (bound : ∀ q, 1155*visits (1048576+a) q < 131*q+520539) :
    ∀ n, ¬haltedBy n 8 := by
  intro n halt
  obtain ⟨_,_,phases⟩ := all_phases ⟨n,halt⟩
  obtain ⟨q,_,_,_,many⟩ := phases a ha
  exact (Nat.not_lt_of_ge many) (bound q)

private theorem visits_mono (t : ℕ) : Monotone (visits t) := by
  apply monotone_nat_of_le_succ
  intro q
  exact Nat.le_add_right _ _

/-- A bound only at powers of two suffices. One may choose any one of
the 1024 alignments. The initial credit permits an additional 450 sparse blocks. -/
theorem nonhalting_of_dyadic_visits {a : ℕ} (ha : a<1024)
    (bound : ∀ j : ℕ, 18*visits (1048576+a) (2^j) ≤ 2^j+8100) :
    ∀ n, ¬haltedBy n 8 := by
  apply nonhalting_of_phase ha
  intro q
  rcases q.eq_zero_or_pos with z|pos
  · rw [z]
    simp [visits]
  let j := Nat.log 2 q
  have low : 2^j ≤ q := Nat.pow_log_le_self 2 (by omega)
  have high : q ≤ 2^(j+1) := (Nat.lt_pow_succ_log_self (by decide) q).le
  have mono := visits_mono (1048576+a) high
  have cap := bound (j+1)
  rw [pow_succ] at cap mono
  omega

set_option exponentiation.threshold 1200 in
theorem visits_eq_card (t q : ℕ) : visits t q =
    ((Finset.range q).filter (fun i =>
      height (t+1024*i) 8 % 2^1024 ∈ SparseBlockResidues.lowBlocks)).card := by
  induction q with
  | zero => simp [visits]
  | succ q ih =>
    rw [visits,ih,Finset.range_succ]
    by_cases h : sparse (height (t+1024*q) 8)
    · have mem := (SparseBlockResidues.mem_mod _).2 h
      simp only [Finset.filter_insert,if_pos h,if_pos mem]
      rw [Finset.card_insert_of_not_mem]
      exact fun hm => Nat.lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
    · have miss := mt (SparseBlockResidues.mem_mod _).1 h
      simp only [Finset.filter_insert,if_neg h,if_neg miss,Nat.add_zero]

#print axioms all_phases
#print axioms nonhalting_of_phase
#print axioms nonhalting_of_dyadic_visits
#print axioms visits_eq_card
end Antihydra.SparseBlockSurvival
