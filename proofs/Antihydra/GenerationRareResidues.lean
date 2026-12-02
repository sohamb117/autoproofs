import proofs.Antihydra.GenerationLastExit
import proofs.Antihydra.SparseBlockResidues
import Mathlib.Data.Nat.Choose.Sum

namespace Antihydra.GenerationRareResidues

open Finset SparseBlockResidues GenerationLastExit
open private add_steps from proofs.Antihydra.PrefixCertificate

/-- The input residues of a length-m block containing at most k even heights. -/
def classes (m k : ℕ) := (range (2^m)).filter (fun x => credit m x ≤ 3*(k:ℤ)-m)

theorem weighted_bound {m k : ℕ} (le : k≤m) :
    2^(m-k)*(classes m k).card ≤ 3^m := by
  unfold classes
  rw [cumulative,Finset.mul_sum]
  have total := add_pow (1:ℕ) 2 m
  simp only [one_pow,one_mul] at total
  change 3^m=_ at total
  rw [total]
  calc
    _ ≤ ∑ i ∈ range (k+1), 2^(m-i)*m.choose i := by
      apply sum_le_sum
      intro i hi
      have ik := mem_range.mp hi
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := sum_le_sum_of_subset (range_mono (by omega))

/-- Fewer than one in 2^40834 input residues can exhibit this deficit. -/
theorem rare : 2^40834*(classes 500000 166666).card < 2^500000 := by
  have weight := weighted_bound (m:=500000) (k:=166666) (by decide)
  rw [show (500000:ℕ)-166666=333334 by decide] at weight
  have base : (3:ℕ)^200 < 2^317 := by
    set_option exponentiation.threshold 320 in decide
  have power : (3:ℕ)^500000 < 2^792500 := calc
    (3:ℕ)^500000 = (3^200)^2500 := pow_mul 3 200 2500
    _ < (2^317)^2500 := Nat.pow_lt_pow_left base (by decide)
    _ = 2^792500 := (pow_mul 2 317 2500).symm
  have upper := lt_of_le_of_lt weight power
  have split : (2:ℕ)^792500=2^333334*2^459166 := (pow_add 2 333334 459166)
  rw [split] at upper
  have small := Nat.lt_of_mul_lt_mul_left (a:=2^333334)
    (b:=(classes 500000 166666).card) (c:=2^459166) upper
  have h := Nat.mul_lt_mul_of_pos_left small (by positivity : 0<2^40834)
  rwa [←pow_add] at h

private theorem mem_of_credit {m k x : ℕ} (bound : credit m x ≤ 3*(k:ℤ)-m) :
    x%2^m ∈ classes m k := by
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
  have l := (lift m (x%2^m) (x/2^m)).2
  rw [Nat.mod_add_div] at l
  rwa [←l]

/-- A single residue set must be visited separately at every specified credit.
All start times come from the same putative halt. -/
theorem simultaneous (halt : ∃ n, haltedBy n 8) :
    ∃ N : ℕ, ∀ w : ℕ, 500000≤w → w≤522585 →
      ∃ s, 1048576≤s ∧ s+500000≤N ∧ credit s 8=(w:ℤ)-1 ∧
        height s 8 % 2^500000 ∈ classes 500000 166666 := by
  obtain ⟨N,late,fail⟩ := failure_after SeedMillion.summary.1 halt
  refine ⟨N,?_⟩
  intro w lo hi
  have fit : (w:ℤ)-1≤credit 1048576 8 := by rw [SeedMillion.summary.2]; omega
  obtain ⟨start,room,level,under⟩ :=
    schedule (T:=1048576) (N:=N) (w:=w) late.le fit (by omega) fail
  let s := last N w
  change 1048576≤s at start
  change s+w≤N at room
  have cut := under 500000 (by decide) (by omega)
  change 3*(evens (s+500000)-evens s)<500000 at cut
  have c := (add_steps s 500000 8).2
  rw [credit_eq_evens,credit_eq_evens] at c
  refine ⟨s,start,by omega,level,mem_of_credit (m:=500000) (k:=166666) (x:=height s 8) ?_⟩
  push_cast at c
  omega

#print axioms rare
#print axioms simultaneous
end Antihydra.GenerationRareResidues
