import proofs.Antihydra.AcceleratedOrbit
import proofs.Antihydra.QuantitativeEF

namespace Antihydra.AcceleratedEstimate

open AcceleratedOrbit QuantitativeEF

private theorem twice_le_pow {t : ℕ} (ht : 4 ≤ t) : 2*t+3 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ]; omega

/-- Invert the prefix count at successive returns. The input is the
    rational Evertse--Ferretti interval theorem used for the seed count. -/
theorem log_elapsed_mul_log_index (E : RationalIntervalTheorem) {k : ℕ}
    (large : 160000 ≤ Nat.log 2 k) :
    Nat.log 2 k * Nat.log 2 (elapsed k) ≤ 40000*k := by
  let w := Nat.log 2 k
  let L := Nat.log 2 (elapsed k)
  let v := Nat.log 2 L
  change 160000 ≤ w at large
  change w*L ≤ 40000*k
  have hk : k ≠ 0 := by
    rintro rfl
    simp [w] at large
  have hN : 1 ≤ elapsed k := (show 1 ≤ k by omega).trans (index_le_elapsed k)
  by_cases close : w ≤ 2*v
  · have estimate := seed_layer_loglog_of_EvertseFerretti E hN
    rw [evens_at_return] at estimate
    change v*L ≤ 10000*k+40000*L at estimate
    have upper : w*L ≤ 2*(v*L) := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right L close
    have absorb : 160000*L ≤ w*L := Nat.mul_le_mul_right L large
    omega
  · let t := w-v-1
    have ht : 4 ≤ t := by dsimp [t]; omega
    have hw : w ≤ 2^t := (show w ≤ 2*t+3 by dsimp [t]; omega).trans (twice_le_pow ht)
    have hL : L ≤ 2^(v+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
    have split : t + (v+1) = w := by dsimp [t]; omega
    calc
      w*L ≤ 2^t*2^(v+1) := Nat.mul_le_mul hw hL
      _ = 2^w := by rw [←pow_add,split]
      _ ≤ k := Nat.pow_log_le_self 2 hk
      _ ≤ 40000*k := by omega

/-- A subexponential upper bound on the cumulative sum of accelerated
    valuations, with the constants and range explicit. -/
theorem elapsed_lt_pow (E : RationalIntervalTheorem) {k : ℕ}
    (large : 160000 ≤ Nat.log 2 k) :
    elapsed k < 2^(40000*k / Nat.log 2 k + 1) := by
  have h := log_elapsed_mul_log_index E large
  have hdiv : Nat.log 2 (elapsed k) ≤ 40000*k / Nat.log 2 k :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa only [Nat.mul_comm] using h)
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (elapsed k)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hdiv))

#print axioms log_elapsed_mul_log_index
#print axioms elapsed_lt_pow

end Antihydra.AcceleratedEstimate
