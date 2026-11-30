import proofs.LucysMoonlight.MachineBridge

/-!
# A lower bound for the actual blank-tape Turing machine

The counted converse retains the fact that every live macro transition takes
at least one raw Turing-machine step. It transfers the certified arithmetic
prefix to a bound on raw execution time, without assuming eventual halting.
-/

namespace Autoproofs.LucysMoonlight

open MachineSupport

private theorem config_eq_of_pair_eq {a b a' b' : Nat}
    (h : (some (a, b) : State) = some (a', b')) :
    Machine.C_Config a b = Machine.C_Config a' b' :=
  congrArg (fun p : Nat × Nat => Machine.C_Config p.1 p.2) (Option.some.inj h)

/-- Every live arithmetic transition is simulated by a positive number of
raw machine steps, with its precise successor configuration. -/
theorem live_step_simulated (a b a' b' : Nat)
    (hs : step (some (a, b)) = some (a', b')) :
    ∃ t, 0 < t ∧ srun Machine.tm (Machine.C_Config a b) t = Machine.C_Config a' b' := by
  let q := b / 3
  let r := b % 3
  have hb : b = 3 * q + r := by dsimp [q, r]; omega
  have hr : r < 3 := by dsimp [r]; omega
  rw [hb] at hs ⊢
  match a, r, hr with
  | 0, 0, _ =>
    have hm : (3*q + 0) % 3 = 0 := by omega
    have hd : (3*q + 0) / 3 = q := by omega
    have hp : (some (2*q, 8) : State) = some (a', b') := by
      simpa [step, hm, hd] using hs
    exact ⟨12*q*q + 29*q + 52, by omega, (Machine.rule_E1 q).trans (config_eq_of_pair_eq hp)⟩
  | 0, 1, _ =>
    have hm : (3*q + 1) % 3 = 1 := by omega
    have hd : (3*q + 1) / 3 = q := by omega
    have hp : (some (0, 8*q+5) : State) = some (a', b') := by
      simpa [step, hm, hd] using hs
    exact ⟨12*q*q + 53*q + 30, by omega, (Machine.rule_E2 q).trans (config_eq_of_pair_eq hp)⟩
  | 0, 2, _ =>
    have hm : (3*q + 2) % 3 = 2 := by omega
    have hd : (3*q + 2) / 3 = q := by omega
    have hp : (some (0, 8*q+5) : State) = some (a', b') := by
      simpa [step, hm, hd] using hs
    exact ⟨12*q*q + 53*q + 28, by omega, (Machine.rule_E3 q).trans (config_eq_of_pair_eq hp)⟩
  | 1, 0, _ =>
    have hm : (3*q + 0) % 3 = 0 := by omega
    have hd : (3*q + 0) / 3 = q := by omega
    have hp : (some (0, 8*q+6) : State) = some (a', b') := by
      simpa [step, hm, hd] using hs
    exact ⟨12*q*q + 53*q + 28, by omega, (Machine.rule_R1 0 q).trans (config_eq_of_pair_eq hp)⟩
  | 1, 1, _ =>
    have hm : (3*q + 1) % 3 = 1 := by omega
    have hd : (3*q + 1) / 3 = q := by omega
    simp [step, hm, hd] at hs
  | 1, 2, _ =>
    have hm : (3*q + 2) % 3 = 2 := by omega
    have hd : (3*q + 2) / 3 = q := by omega
    have hp : (some (2*q+4, 8) : State) = some (a', b') := by
      simpa [step, hm, hd] using hs
    exact ⟨12*q*q + 77*q + 160, by omega, (Machine.rule_E4 q).trans (config_eq_of_pair_eq hp)⟩
  | a+2, 0, _ =>
    have hm : (3*q + 0) % 3 = 0 := by omega
    have hd : (3*q + 0) / 3 = q := by omega
    have hp : (some (a+1, 8*q+6) : State) = some (a', b') := by
      simpa [step, hm, hd] using hs
    exact ⟨12*q*q + 53*q + 28, by omega, (Machine.rule_R1 (a+1) q).trans (config_eq_of_pair_eq hp)⟩
  | a+2, 1, _ =>
    have hm : (3*q + 1) % 3 = 1 := by omega
    have hd : (3*q + 1) / 3 = q := by omega
    have hp : (some (a, 8*q+16) : State) = some (a', b') := by
      simpa [step, hm, hd] using hs
    exact ⟨12*q*q + 77*q + 103, by omega, (Machine.rule_R2 a q).trans (config_eq_of_pair_eq hp)⟩
  | a+2, 2, _ =>
    have hm : (3*q + 2) % 3 = 2 := by omega
    have hd : (3*q + 2) / 3 = q := by omega
    have hp : (some (a, 8*q+22) : State) = some (a', b') := by
      simpa [step, hm, hd] using hs
    exact ⟨12*q*q + 101*q + 184, by omega, (Machine.rule_R3 a q).trans (config_eq_of_pair_eq hp)⟩
  | _, _+3, h => omega

/-- A halted arithmetic run remains halted at every later macro time. -/
theorem run_halt_mono (s : State) (n m : Nat) (hnm : n ≤ m)
    (hn : run n s = none) : run m s = none := by
  have he : m = n + (m - n) := by omega
  rw [he, run_add, hn, run_halt]

/-- If the raw machine has halted within `n` steps from a macro configuration,
the arithmetic recurrence has halted within `n` macro steps. -/
theorem raw_halt_implies_macro_within : ∀ (n a b : Nat),
    (srun Machine.tm (Machine.C_Config a b) n).state = none →
      run n (some (a, b)) = none := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro a b hn
    have hnpos : 0 < n := by
      by_cases hz : n = 0
      · subst n
        simp [srun, Machine.C_Config] at hn
      · omega
    cases hs : step (some (a, b)) with
    | none =>
      rw [show n = (n - 1) + 1 by omega, run, hs]
    | some p =>
      rcases p with ⟨a', b'⟩
      obtain ⟨t, ht, hsim⟩ := live_step_simulated a b a' b' hs
      have htn : t ≤ n := by
        by_cases htn : t ≤ n
        · exact htn
        · have hstill : (srun Machine.tm (Machine.C_Config a b) t).state = none := by
            rw [show t = n + (t - n) by omega, srun_add,
              srun_halted Machine.tm _ hn (t - n)]
            exact hn
          rw [hsim] at hstill
          simp [Machine.C_Config] at hstill
      have htail : (srun Machine.tm (Machine.C_Config a' b') (n - t)).state = none := by
        rw [show n = t + (n - t) by omega, srun_add, hsim] at hn
        exact hn
      have hmacro := ih (n - t) (by omega) a' b' htail
      have hlong := run_halt_mono (some (a', b')) (n - t) (n - 1) (by omega) hmacro
      rw [show n = (n - 1) + 1 by omega, run, hs]
      exact hlong

/-- Any actual blank-tape halting time exceeds the certified macro prefix
plus the two raw steps needed to enter `C(0,0)`. -/
theorem actualMachine_halting_time_lower_bound (n : Nat)
    (hn : (srun Machine.tm (sinitConfig 6) n).state = none) :
    6824 + 4 * 10 ^ 2901 < n := by
  have hn2 : 2 ≤ n := by
    by_cases h : 2 ≤ n
    · exact h
    · have hnsmall : n = 0 ∨ n = 1 := by omega
      rcases hnsmall with rfl | rfl
      · simp [srun, sinitConfig] at hn
      · simp [srun, sinitConfig, sstep, Machine.tm] at hn
  have htail : (srun Machine.tm (Machine.C_Config 0 0) (n - 2)).state = none := by
    rw [show n = 2 + (n - 2) by omega, srun_add, Machine.init_to_C00] at hn
    exact hn
  have hmacro := raw_halt_implies_macro_within (n - 2) 0 0 htail
  have hbound := blank_halting_time_lower_bound (n - 2) hmacro
  omega

end Autoproofs.LucysMoonlight
