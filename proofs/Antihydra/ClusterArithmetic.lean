import proofs.Antihydra.QuantitativeWindows
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.FieldSimp

namespace Antihydra.ClusterArithmetic

open Finset QuantitativeWindows

/-- The sum of the orbit weights at the selected absolute times. -/
def cluster (n : ℕ) (S : Finset ℕ) : ℕ := ∑ t ∈ S, weight n t

/-- The integer remaining after removing the two endpoint powers. -/
def unitPart (S : Finset ℕ) (a b : ℕ) : ℕ :=
  ∑ t ∈ S, 2^(t-a)*3^(b-t)

theorem cluster_pos (n : ℕ) (S : Finset ℕ) (hS : S.Nonempty) : 0 < cluster n S :=
  Finset.sum_pos (fun t _ => by unfold weight; positivity) hS

theorem unitPart_pos (S : Finset ℕ) (a b : ℕ) (hS : S.Nonempty) :
    0 < unitPart S a b :=
  Finset.sum_pos (fun t _ => by positivity) hS

theorem cluster_factor {n a b : ℕ} {S : Finset ℕ}
    (bounds : ∀ t ∈ S, a ≤ t ∧ t ≤ b) (hb : b < 2*n) :
    cluster n S = 2^a * 3^(2*n-1-b) * unitPart S a b := by
  unfold cluster unitPart
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨hat,htb⟩ := bounds t ht
  have e₂ : a+(t-a) = t := by omega
  have e₃ : (2*n-1-b)+(b-t) = 2*n-1-t := by omega
  unfold weight
  rw [← e₂, pow_add]
  rw [e₂, ← e₃, pow_add]
  ring

private theorem full_interval (w : ℕ) :
    (∑ j ∈ range (w+1), 2^j*3^(w-j)) + 2^(w+1) = 3^(w+1) := by
  induction w with
  | zero => decide
  | succ w ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, pow_zero, one_mul, Nat.sub_zero,
      pow_succ (2:ℕ) _]
    have eq : (∑ i ∈ range (w+1), 2^i*2*3^(w-i)) =
        (∑ i ∈ range (w+1), 2^i*3^(w-i))*2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [eq, pow_succ (3:ℕ) (w+1)]
    nlinarith [ih, pow_succ (2:ℕ) w]

/-- An arbitrary cluster is bounded by the sum over the complete interval.
    Equality holds for the complete interval. -/
theorem unitPart_bound {S : Finset ℕ} {a b : ℕ}
    (bounds : ∀ t ∈ S, a ≤ t ∧ t ≤ b) :
    unitPart S a b + 2^(b-a+1) ≤ 3^(b-a+1) := by
  let T := S.image (fun t => t-a)
  have subset : T ⊆ range (b-a+1) := by
    intro k hk
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hk
    have h := bounds t ht
    exact Finset.mem_range.mpr (by omega)
  have sum_eq : unitPart S a b = ∑ j ∈ T, 2^j*3^(b-a-j) := by
    unfold unitPart T
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro t ht
      have h := bounds t ht
      rw [show b-a-(t-a) = b-t by omega]
    · intro t ht u hu eq
      have h := bounds t ht
      have h' := bounds u hu
      omega
  rw [sum_eq, ←full_interval (b-a)]
  exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset subset) _

/-- At two only the earliest term survives modulo the prime, and at three
    only the latest term survives. -/
theorem unitPart_coprime {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (bounds : ∀ t ∈ S, a ≤ t ∧ t ≤ b) : Nat.Coprime (unitPart S a b) 6 := by
  let f := fun t : ℕ => 2^(t-a)*3^(b-t)
  have p₂ : 2 ∣ ∑ t ∈ S.erase a, f t := by
    apply Finset.dvd_sum
    intro t ht
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp ht
    have h := bounds t hmem
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have p₃ : 3 ∣ ∑ t ∈ S.erase b, f t := by
    apply Finset.dvd_sum
    intro t ht
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp ht
    have h := bounds t hmem
    exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have h₂ : Nat.Coprime 2 (unitPart S a b) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    change ¬2 ∣ ∑ t ∈ S, f t
    rw [← Finset.sum_erase_add S f ha, ←Nat.dvd_add_iff_right p₂]
    simpa [f] using Nat.prime_two.coprime_iff_not_dvd.mp
      ((by decide : Nat.Coprime 2 3).pow_right (b-a))
  have h₃ : Nat.Coprime 3 (unitPart S a b) := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    change ¬3 ∣ ∑ t ∈ S, f t
    rw [← Finset.sum_erase_add S f hb, ←Nat.dvd_add_iff_right p₃]
    simpa [f] using Nat.prime_three.coprime_iff_not_dvd.mp
      ((by decide : Nat.Coprime 3 2).pow_right (b-a))
  exact h₂.symm.mul_right h₃.symm

/-- Endpoint factorization and size of a nonempty cluster. -/
theorem cluster_spec (n : ℕ) (S : Finset ℕ) (hS : S.Nonempty)
    (hwin : ∀ t ∈ S, t < 2*n) :
    let a := S.min' hS
    let b := S.max' hS
    let u := unitPart S a b
    0 < cluster n S ∧ cluster n S = 2^a*3^(2*n-1-b)*u ∧
      0 < u ∧ u+2^(b-a+1) ≤ 3^(b-a+1) ∧ Nat.Coprime u 6 := by
  have bounds : ∀ t ∈ S, S.min' hS ≤ t ∧ t ≤ S.max' hS :=
    fun t ht => ⟨S.min'_le t ht,S.le_max' t ht⟩
  exact ⟨cluster_pos n S hS, cluster_factor bounds (hwin _ (S.max'_mem hS)),
    unitPart_pos _ _ _ hS, unitPart_bound bounds,
    unitPart_coprime (S.min'_mem hS) (S.max'_mem hS) bounds⟩

/-- The extremal times are the exact valuations, also when the cluster is a singleton. -/
theorem cluster_valuations (n : ℕ) (S : Finset ℕ) (hS : S.Nonempty)
    (hwin : ∀ t ∈ S, t < 2*n) :
    padicValNat 2 (cluster n S) = S.min' hS ∧
      padicValNat 3 (cluster n S) = 2*n-1-S.max' hS := by
  obtain ⟨_,hfac,hpos,_,hunit⟩ := cluster_spec n S hS hwin
  obtain ⟨h₂,h₃⟩ := Nat.coprime_mul_iff_right.mp
    (show Nat.Coprime _ (2*3) from hunit)
  rw [hfac,padicValNat.mul (by positivity) hpos.ne',
    padicValNat.mul (by positivity) hpos.ne',
    padicValNat.eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp h₂.symm),
    padicValNat.eq_zero_of_not_dvd (Nat.prime_three.coprime_iff_not_dvd.mp h₃.symm),
    Nat.add_zero,Nat.add_zero]
  exact ⟨padicValNat_mul_pow_left _ _ (by decide),padicValNat_mul_pow_right _ _ (by decide)⟩

/-- Exact local norms of the cluster in the normalized linear forms. -/
theorem cluster_norms (n : ℕ) (S : Finset ℕ) (hS : S.Nonempty)
    (hwin : ∀ t ∈ S, t < 2*n) :
    padicNorm 2 (cluster n S) = ((2:ℚ)⁻¹)^(S.min' hS) ∧
      padicNorm 3 (cluster n S) = ((3:ℚ)⁻¹)^(2*n-1-S.max' hS) := by
  have hn : (cluster n S:ℚ) ≠ 0 := by exact_mod_cast (cluster_pos n S hS).ne'
  obtain ⟨h₂,h₃⟩ := cluster_valuations n S hS hwin
  simp only [padicNorm.eq_zpow_of_nonzero hn, padicValRat.of_nat, h₂, h₃,
    zpow_neg,zpow_natCast,inv_pow,Nat.cast_ofNat,and_self]

/-- The product of the real size and the two finite-place norms is exactly
    the positive integer remaining after the endpoint factors are removed. -/
theorem cluster_product (n : ℕ) (S : Finset ℕ) (hS : S.Nonempty)
    (hwin : ∀ t ∈ S, t < 2*n) :
    (cluster n S : ℚ)*padicNorm 2 (cluster n S)*padicNorm 3 (cluster n S) =
      (unitPart S (S.min' hS) (S.max' hS) : ℚ) := by
  obtain ⟨h₂,h₃⟩ := cluster_norms n S hS hwin
  obtain ⟨_,hfac,_,_,_⟩ := cluster_spec n S hS hwin
  rw [h₂,h₃,hfac]
  push_cast
  rw [inv_pow,inv_pow]
  field_simp

#print axioms cluster_spec
#print axioms cluster_product

end Antihydra.ClusterArithmetic
