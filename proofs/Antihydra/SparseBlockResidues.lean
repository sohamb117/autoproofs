import proofs.Antihydra.Proof
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Choose.Basic

namespace Antihydra.SparseBlockResidues

open Finset

set_option exponentiation.threshold 1200

/-- Number of even heights among the first n rounds from an arbitrary x. -/
def evenCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => evenCount n x + if height n x%2=0 then 1 else 0

theorem credit_count (n x : ℕ) : credit n x=3*(evenCount n x:ℤ)-n := by
  induction n with
  | zero => simp [credit,evenCount]
  | succ n ih =>
    rw [credit,evenCount,ih]
    split <;> push_cast <;> omega

private theorem two_lifts (n x : ℕ) :
    (evenCount (n+1) x=evenCount n x+1 ∧ evenCount (n+1) (2^n+x)=evenCount n x) ∨
    (evenCount (n+1) x=evenCount n x ∧ evenCount (n+1) (2^n+x)=evenCount n x+1) := by
  have hl := lift n x 1
  simp only [Nat.mul_one, Nat.add_comm x (2^n)] at hl
  have eq : evenCount n (2^n+x)=evenCount n x := by
    have val := hl.2
    rw [credit_count,credit_count] at val
    omega
  have odd : (3:ℕ)^n%2=1 := by simp [Nat.pow_mod]
  simp only [evenCount,eq,hl.1]
  by_cases p : height n x%2=0
  · left
    simp [p,show (height n x+3^n)%2≠0 by omega]
  · right
    simp [p,show (height n x+3^n)%2=0 by omega]

/-- The dyadic residue histogram of the actual floor map is exactly binomial. -/
theorem histogram (n k : ℕ) :
    ((range (2^n)).filter (fun x => evenCount n x=k)).card=n.choose k := by
  simp only [card_filter]
  induction n generalizing k with
  | zero =>
    cases k <;> simp [evenCount]
  | succ n ih =>
    rw [pow_succ,Nat.mul_two,sum_range_add,←sum_add_distrib]
    cases k with
    | zero =>
      have pair (r : ℕ) :
          (if evenCount (n+1) r=0 then 1 else 0)+
          (if evenCount (n+1) (2^n+r)=0 then 1 else 0)=
          (if evenCount n r=0 then 1 else 0) := by
        obtain ⟨a,b⟩|⟨a,b⟩ := two_lifts n r <;> simp [a,b]
      simp_rw [pair]
      simpa using ih 0
    | succ k =>
      have pair (r : ℕ) :
          (if evenCount (n+1) r=k+1 then 1 else 0)+
          (if evenCount (n+1) (2^n+r)=k+1 then 1 else 0)=
          (if evenCount n r=k then 1 else 0)+(if evenCount n r=k+1 then 1 else 0) := by
        obtain ⟨a,b⟩|⟨a,b⟩ := two_lifts n r
        · simp only [a,b,Nat.add_right_cancel_iff]
        · simp only [a,b,Nat.add_right_cancel_iff]
          exact add_comm _ _
      simp_rw [pair]
      rw [sum_add_distrib,ih,ih,Nat.choose_succ_succ]

theorem cumulative (n k : ℕ) :
    ((range (2^n)).filter (fun x => credit n x≤3*(k:ℤ)-n)).card=
      ∑ i ∈ range (k+1), n.choose i := by
  have eq : (range (2^n)).filter (fun x => credit n x≤3*(k:ℤ)-n) =
      (range (2^n)).filter (fun x => evenCount n x∈range (k+1)) := by
    ext x
    simp only [mem_filter,mem_range,credit_count]
    omega
  rw [eq,←sum_card_fiberwise_eq_card_filter]
  simp_rw [histogram]

/-- Accumulate a Pascal row via successive exact ratios without expanding
a 1024-deep branching recursion. -/
private def accumulate (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, total => total
  | m+1, k, term, total =>
    let next := term*(n-k)/(k+1)
    accumulate n m (k+1) next (total+next)

private theorem accumulate_spec (n m k : ℕ) : accumulate n m k (n.choose k)
    (∑ i ∈ range (k+1), n.choose i)=∑ i ∈ range (k+m+1), n.choose i := by
  induction m generalizing k with
  | zero => simp [accumulate]
  | succ m ih =>
    have ratio : n.choose k*(n-k)/(k+1)=n.choose (k+1) := by
      rw [←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]
    rw [accumulate,ratio,←sum_range_succ,ih]
    congr 2
    omega

/-- Ordinary starting heights in [0,2^1024) with at most 384 even rounds. -/
def lowBlocks : Finset ℕ := (range (2^1024)).filter (fun x => credit 1024 x≤128)

/-- Testing the canonical residue agrees with the block at the original height. -/
theorem mem_mod (x : ℕ) : x%2^1024∈lowBlocks ↔ credit 1024 x≤128 := by
  have val := (lift 1024 (x%2^1024) (x/2^1024)).2
  rw [Nat.mod_add_div] at val
  simp only [lowBlocks,mem_filter,mem_range,val]
  exact and_iff_right (Nat.mod_lt x (by positivity))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem lowBlocks_between : 2^973<lowBlocks.card ∧ lowBlocks.card<2^974 := by
  have mass := cumulative 1024 384
  change lowBlocks.card=_ at mass
  rw [mass]
  have value := accumulate_spec 1024 384 0
  simp only [zero_add,Nat.choose_zero_right, Finset.sum_range_one] at value
  rw [←value]
  decide

theorem lowBlocks_lt : lowBlocks.card<2^974 := lowBlocks_between.2

theorem fraction_lt : 2^50*lowBlocks.card<2^1024 := by
  have h := Nat.mul_lt_mul_of_pos_left lowBlocks_lt (by positivity : 0<2^50)
  rwa [←pow_add] at h

#print axioms histogram
#print axioms lowBlocks_lt
#print axioms fraction_lt

end Antihydra.SparseBlockResidues
