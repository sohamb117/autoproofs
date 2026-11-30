import proofs.Antihydra.QuantitativeWindows

namespace Antihydra.QuantitativeLayers

open Finset QuantitativeWindows

open private evens_mono telescope from proofs.Antihydra.QuantitativeWindows

/-- Summing the number of sparse windows over all thresholds below m pays
    for the total deficit below m across the first L windows. -/
theorem layers (m L : ℕ) : m*L ≤ evens (2^L) + ∑ k ∈ range m, (sparse k L).card := by
  classical
  have row (j : ℕ) :
      m ≤ windowCount j + ((range m).filter (fun k => windowCount j ≤ k)).card := by
    have h := filter_card_add_filter_neg_card_eq_card (s:=range m) (p:=fun k => windowCount j ≤ k)
    have sub : ((range m).filter (fun k => ¬ windowCount j ≤ k)) ⊆ range (windowCount j) := by
      intro k hk
      exact mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hk).2)
    have z := card_le_card sub
    rw [card_range] at h z
    omega
  have swap : (∑ j ∈ range L, ((range m).filter (fun k => windowCount j ≤ k)).card) =
      ∑ k ∈ range m, (sparse k L).card := by
    simp only [sparse,card_filter]
    exact sum_comm
  have t := telescope L
  calc
    m*L = ∑ _j ∈ range L, m := by simp [Nat.mul_comm]
    _ ≤ ∑ j ∈ range L, (windowCount j + ((range m).filter (fun k => windowCount j ≤ k)).card) :=
      sum_le_sum (fun j _ => row j)
    _ ≤ _ := by rw [sum_add_distrib,swap]; omega

private theorem sum_budget (m : ℕ) :
    (∑ k ∈ range m, budget k) ≤ 2*2^(10000*(m+1)) := by
  induction m with
  | zero => simp only [range_zero,sum_empty,Nat.zero_le]
  | succ m ih =>
    rw [sum_range_succ]
    have h : 2 * 2^(10000*(m+1)) ≤ 2^(10000*(m+2)) := by
      rw [Nat.mul_comm 2,←pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    change _ + 2^(10000*(m+2)) ≤ 2*2^(10000*(m+2))
    omega

/-- Effective lower bound at all positive N, with leading coefficient 1/10000
    and additive error four times the number of complete dyadic windows. -/
theorem seed_layer_loglog_from_budget
    (cover : ∀ K L, (sparse K L).card ≤ budget K) {N : ℕ} (hN : 1 ≤ N) :
    Nat.log 2 (Nat.log 2 N) * Nat.log 2 N ≤ 10000*evens N + 40000*Nat.log 2 N := by
  let L := Nat.log 2 N
  let v := Nat.log 2 L
  change v*L ≤ 10000*evens N+40000*L
  by_cases small : v ≤ 40000
  · exact (Nat.mul_le_mul_right L small).trans (Nat.le_add_left _ _)
  have hL : L ≠ 0 := by intro h; simp [v,h] at small
  let m := v/10000-1
  have vm : v ≤ 10000*(m+2) := by dsimp [m]; omega
  have hm : 10000*(m+1) ≤ v := by dsimp [m]; omega
  have b : 2^(10000*(m+1)) ≤ L :=
    (Nat.pow_le_pow_right (by decide) hm).trans (Nat.pow_log_le_self 2 hL)
  have sparse_le : (∑ k ∈ range m, (sparse k L).card) ≤ 2*L :=
    ((sum_le_sum (fun k _ => cover k L)).trans (sum_budget m)).trans (Nat.mul_le_mul_left 2 b)
  have e := evens_mono (Nat.pow_log_le_self 2 (by omega : N ≠ 0))
  have w : m*L ≤ evens N + 2*L := (layers m L).trans (Nat.add_le_add e sparse_le)
  calc
    v*L ≤ (10000*(m+2))*L := Nat.mul_le_mul_right _ vm
    _ = 10000*(m*L)+20000*L := by ring
    _ ≤ 10000*(evens N+2*L)+20000*L := Nat.add_le_add_right (Nat.mul_le_mul_left _ w) _
    _ = 10000*evens N+40000*L := by ring

#print axioms seed_layer_loglog_from_budget

end Antihydra.QuantitativeLayers
