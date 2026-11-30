import proofs.LucysMoonlight.Proof

/-!
# Parity of checkpoints reached from the blank arithmetic start

Every macro transition whose second output counter is eight has an even
first output counter. Consequently an odd checkpoint such as `(33,8)` is
not reachable from the blank arithmetic start `(0,0)`.

This separates experiments at arbitrary odd checkpoints from the blank
orbit. It does not exclude an even child of such an odd checkpoint from
blank reachability and does not decide the machine's halting behavior.
-/

namespace Autoproofs.LucysMoonlight

/-- Only reset branches can produce second counter eight, and their first
counter is even. The input state is completely arbitrary. -/
theorem step_checkpoint_even (s : State) (a : Nat)
    (h : step s = some (a, 8)) : a % 2 = 0 := by
  cases s with
  | none => simp only [step] at h; cases h
  | some p =>
    obtain ⟨x, b⟩ := p
    simp only [step] at h
    split at h
    · split at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> omega
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        omega
      · split at h
        · split at h
          · cases h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            omega
        · split at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> omega

private theorem checkpoint_run_one (s : State) : run 1 s = step s := by
  cases hs : step s with
  | none => simp only [run, hs]
  | some p => cases p; simp only [run, hs]

/-- Every positive macro run from any starting state has an even counter
whenever its endpoint is a checkpoint with second counter eight. -/
theorem positive_run_checkpoint_even (k a : Nat) (s : State) (hk : 0 < k)
    (h : run k s = some (a, 8)) : a % 2 = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [run_add, checkpoint_run_one] at h
    exact step_checkpoint_even (run k s) a h

/-- The zero-step blank state is not a checkpoint; every reached checkpoint
therefore satisfies the same parity restriction. -/
theorem blank_checkpoint_even (k a : Nat)
    (h : run k (some (0, 0)) = some (a, 8)) : a % 2 = 0 := by
  cases k with
  | zero => simp only [run, Option.some.injEq, Prod.mk.injEq] at h; omega
  | succ k =>
    exact positive_run_checkpoint_even (k+1) a (some (0, 0)) (by omega) h

/-- Odd supplied checkpoint counters cannot be on the blank arithmetic orbit. -/
theorem odd_checkpoint_not_blank_reachable (a : Nat) (ha : a % 2 = 1) :
    ¬ ∃ k, run k (some (0, 0)) = some (a, 8) := by
  intro ⟨k, hk⟩
  have he := blank_checkpoint_even k a hk
  omega

/-- The odd parent used in an arbitrary-start probe is not a blank checkpoint.
This theorem makes no claim about reachability of its even reset child. -/
theorem checkpoint_33_not_blank_reachable :
    ¬ ∃ k, run k (some (0, 0)) = some (33, 8) := by
  exact odd_checkpoint_not_blank_reachable 33 (by decide)

end Autoproofs.LucysMoonlight
