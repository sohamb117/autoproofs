import proofs.LucysMoonlight.MachineBridge

/-!
# A sufficient certificate for halting within one main phase

The invariant here excludes reset boundaries, not halting states. Closure
under the funded main steps, together with the strictly decreasing first
counter, proves finite halting. No predicate containing the large checkpoint
is supplied or asserted to exist in this file.
-/

namespace Autoproofs.LucysMoonlight

/-- The three main relations in the native carry checker, with all variables
natural. Their equations alone enforce the fuel and residue guards. -/
def MainRelation (p q : Nat × Nat) : Prop :=
  (p.1 = q.1 + 1 ∧ 3*q.2 = 8*p.2 + 18) ∨
  (p.1 = q.1 + 2 ∧ 3*q.2 = 8*p.2 + 40) ∨
  (p.1 = q.1 + 2 ∧ 3*q.2 = 8*p.2 + 50)

theorem main_relation_iff (a b c d : Nat) :
    MainRelation (a,b) (c,d) ↔
      mainCost b ≤ a ∧ c = a - mainCost b ∧ d = mainStep b := by
  constructor
  · intro h
    rcases h with h | h | h
    · have hb : b % 3 = 0 := by simp only at h; omega
      simp only [mainCost, mainStep, if_pos hb]
      simp only at h
      omega
    · have hb : b % 3 = 1 := by simp only at h; omega
      have hn : b % 3 ≠ 0 := by omega
      simp only [mainCost, mainStep, if_neg hn, if_pos hb]
      simp only at h
      omega
    · have hb : b % 3 = 2 := by simp only at h; omega
      have hn0 : b % 3 ≠ 0 := by omega
      have hn1 : b % 3 ≠ 1 := by omega
      simp only [mainCost, mainStep, if_neg hn0, if_neg hn1]
      simp only at h
      omega
  · rintro ⟨ha, rfl, rfl⟩
    by_cases hb0 : b % 3 = 0
    · left
      simp only [mainCost, mainStep, if_pos hb0] at *
      omega
    · by_cases hb1 : b % 3 = 1
      · right; left
        simp only [mainCost, mainStep, if_neg hb0, if_pos hb1] at *
        omega
      · right; right
        simp only [mainCost, mainStep, if_neg hb0, if_neg hb1] at *
        omega

/-- A predicate whose members cannot leave the main phase except by halting. -/
structure MainPhaseCertificate (I : Nat → Nat → Prop) : Prop where
  excludes_zero : ∀ b, ¬ I 0 b
  excludes_reset : ∀ b, b % 3 = 2 → ¬ I 1 b
  closed : ∀ a b, mainCost b ≤ a → I a b →
    I (a - mainCost b) (mainStep b)

/-- The three main rules are exact whenever their fuel cost is available,
including the one-fuel residue-zero rule. -/
theorem funded_main_step (a b : Nat) (ha : mainCost b ≤ a) :
    step (some (a, b)) = some (a - mainCost b, mainStep b) := by
  by_cases h : 2 ≤ a
  · exact main_step a b h
  · have hb : b % 3 = 0 := by
      unfold mainCost at ha
      split at ha <;> omega
    have ha1 : a = 1 := by simp only [mainCost, if_pos hb] at ha; omega
    subst a
    simp [step, mainCost, mainStep, hb]

/-- Every member of such a predicate halts in at most its initial fuel
number of macro transitions, including the final transition to `none`. -/
theorem main_phase_certificate_halts {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) (a b : Nat) (hi : I a b) :
    ∃ n, n ≤ a ∧ run n (some (a, b)) = none := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha0 : a = 0
    · subst a
      exact False.elim (hI.excludes_zero b hi)
    by_cases hfund : mainCost b ≤ a
    · have hc : 0 < mainCost b := by unfold mainCost; split <;> omega
      have hnext := hI.closed a b hfund hi
      obtain ⟨n, hn, hrun⟩ := ih (a - mainCost b) (by omega) (mainStep b) hnext
      refine ⟨n+1, by omega, ?_⟩
      simpa only [run, funded_main_step a b hfund] using hrun
    · have hcost : mainCost b ≤ 2 := by unfold mainCost; split <;> omega
      have ha1 : a = 1 := by omega
      subst a
      have hb0 : b % 3 ≠ 0 := by
        intro hb
        simp only [mainCost, if_pos hb] at hfund
        omega
      have hb2 : b % 3 ≠ 2 := by
        intro hb
        exact hI.excludes_reset b hb hi
      have hb1 : b % 3 = 1 := by omega
      refine ⟨1, by decide, ?_⟩
      simp [run, step, hb0, hb1]

/-- Conditional bridge from a main-phase certificate containing the known
large checkpoint to halting of the blank arithmetic start. The membership
hypothesis is the currently missing certificate, not a theorem here. -/
theorem blank_halts_of_main_phase_certificate {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) (hi : I checkpointCounter 8) : Halts := by
  obtain ⟨n, _, hn⟩ := main_phase_certificate_halts hI checkpointCounter 8 hi
  exact ⟨6822+n, by rw [run_add, checkpoint_large]; exact hn⟩

/-- The same sufficient certificate would establish halting of the actual
six-state machine through the already checked simulation bridge. -/
theorem actualMachine_halts_of_main_phase_certificate {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) (hi : I checkpointCounter 8) :
    ∃ k, (MachineSupport.srun Machine.tm (MachineSupport.sinitConfig 6) k).state = none :=
  actualMachine_halts_iff.mpr (blank_halts_of_main_phase_certificate hI hi)

end Autoproofs.LucysMoonlight
