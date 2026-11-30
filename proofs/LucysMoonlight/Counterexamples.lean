import proofs.LucysMoonlight.ResetInverse

/-!
# Certified counterexamples to overbroad Moonlight invariants

Every example in this file starts at an explicitly supplied arithmetic
configuration. None asserts reachability from the blank tape or settles
`Autoproofs.LucysMoonlight.Halts`.

The examples refute three stronger claims: that every reset output survives,
that every reset from an arbitrary zero-counter state survives, and that completed zero-reset outputs
increase monotonically with their checkpoint parents. The last example uses
two even parents and actual single-phase `ResetCertificate.zero` witnesses.
The arbitrary zero-counter example does not refute a claim restricted to
zero excursions entered from the universal checkpoint main orbit.
-/

namespace Autoproofs.LucysMoonlight.Counterexamples

/-- An arbitrary even checkpoint can reset to a checkpoint which later halts. -/
theorem reset_12 : run 7 (some (12, 8)) = some (4232, 8) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Halting from the supplied checkpoint `(4232,8)`, not from the blank tape. -/
theorem halt_4232 : run 2559 (some (4232, 8)) = none := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The preceding reset and halting suffix compose to an actual run. -/
theorem halt_12 : run 2566 (some (12, 8)) = none := by
  decide +kernel

/-- A zero update from an arbitrary state, outside the blank-orbit claim. -/
theorem zero_update_16 : step (some (0, 16)) = some (0, 45) := by
  decide +kernel

/-- Its next transition is a reset whose output is 14 modulo 16. -/
theorem zero_reset_45 : step (some (0, 45)) = some (30, 8) := by
  decide +kernel

/-- That zero-reset output nevertheless halts. -/
theorem halt_30 : run 17 (some (30, 8)) = none := by
  decide +kernel

theorem zero_reset_16 : run 2 (some (0, 16)) = some (30, 8) := by
  decide +kernel

theorem halt_from_zero_16 : run 19 (some (0, 16)) = none := by
  decide +kernel

/-- Completed zero-reset output from the supplied checkpoint parent 106. -/
def zeroOutput106 : Nat := 140798331682995129670378273542958830

/-- Completed zero-reset output from the supplied checkpoint parent 110. -/
def zeroOutput110 : Nat := 57420441154205565143604374910

set_option maxRecDepth 10000 in
/-- The smaller parent has 61 main steps followed by 19 zero updates. -/
theorem reset_106 :
    run 81 (some (106, 8)) = some (zeroOutput106, 8) := by
  decide +kernel

set_option maxRecDepth 10000 in
/-- The larger parent has 64 main steps followed by just one zero update. -/
theorem reset_110 :
    run 66 (some (110, 8)) = some (zeroOutput110, 8) := by
  decide +kernel

set_option maxRecDepth 10000 in
/-- A guarded single-phase certificate, including every zero-loop exit check. -/
theorem zero_certificate_106 : ResetCertificate 106 zeroOutput106 := by
  apply ResetCertificate.zero 61 18 567755826842120456131830365
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have h : ∀ i : Fin 18,
        zeroRun i.val 567755826842120456131830365 % 3 ≠ 0 := by
      decide +kernel
    exact fun i hi => h ⟨i, hi⟩
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
/-- Here the first zero update is already followed by the zero exit. -/
theorem zero_certificate_110 : ResetCertificate 110 zeroOutput110 := by
  apply ResetCertificate.zero 64 0 10766332716413543464425820296
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  · decide +kernel
  · decide +kernel

/-- The zero-reset family is not increasing in its even checkpoint parent.
These explicit inputs are not claimed to be blank-tape checkpoints. -/
theorem zero_reset_order_reversal :
    (106 : Nat) < 110 ∧
    106 % 2 = 0 ∧ 110 % 2 = 0 ∧
    ResetCertificate 106 zeroOutput106 ∧
    ResetCertificate 110 zeroOutput110 ∧
    zeroOutput110 < zeroOutput106 := by
  exact ⟨by decide, by decide, by decide, zero_certificate_106,
    zero_certificate_110, by decide +kernel⟩

end Autoproofs.LucysMoonlight.Counterexamples
