import proofs.LucysMoonlight.Machine
import proofs.LucysMoonlight.Proof

/-!
# Identification of the checked machine reduction with the research recurrence

`Machine.lean` proves the reduction from the actual blank-tape Turing machine.
The definitions in `Proof.lean` were introduced independently. These theorems
identify their transitions and finite iterations extensionally, so the existing
open predicate `Halts` is exactly the machine's blank-tape halting question.
-/

namespace Autoproofs.LucysMoonlight

/-- The independently defined arithmetic transitions agree on every pair. -/
theorem machine_f_eq_step (ab : Nat × Nat) :
    Machine.f ab = step (some ab) := by
  rcases ab with ⟨a, b⟩
  simp only [Machine.f, step]
  repeat (first | split | simp_all)

/-- The two short-circuiting finite iterations have identical results. -/
theorem machine_fiter_eq_run (k : Nat) (ab : Nat × Nat) :
    Machine.fiter k ab = run k (some ab) := by
  induction k generalizing ab with
  | zero => rfl
  | succ k ih =>
    simp only [Machine.fiter, run, ← machine_f_eq_step]
    cases h : Machine.f ab with
    | none => rfl
    | some ab' =>
      rcases ab' with ⟨a, b⟩
      exact ih (a, b)

/-- Lucy's Moonlight halts on its actual all-zero tape exactly when the
existing arithmetic predicate `Halts` holds. Neither side is asserted here. -/
theorem actualMachine_halts_iff :
    (∃ k, (MachineSupport.srun Machine.tm (MachineSupport.sinitConfig 6) k).state = none) ↔
      Halts := by
  simpa only [machine_fiter_eq_run, Halts] using Machine.tm_halt_iff_math

end Autoproofs.LucysMoonlight
