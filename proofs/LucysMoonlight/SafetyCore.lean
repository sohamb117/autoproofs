import proofs.LucysMoonlight.Proof

/-!
# Safety predicates for the exact arithmetic recurrence

The definitions here describe a hypothetical inductive safety invariant.
No such predicate containing the blank start is asserted to exist.
-/

namespace Autoproofs.LucysMoonlight.Safety

abbrev Predicate := Nat → Nat → Prop

/-- An invariant excludes the exact halting branch and contains every live
successor of each of its points. -/
structure SafeInvariant (I : Predicate) : Prop where
  avoids : ∀ a b, I a b → a = 1 → b % 3 = 1 → False
  closed : ∀ a b a' b', I a b →
    step (some (a, b)) = some (a', b') → I a' b'

/-- A full arithmetic ray, including every nonnegative parameter value. -/
def Ray (I : Predicate) (a b u v : Nat) : Prop :=
  ∀ t, I (a + u*t) (b + v*t)

theorem SafeInvariant.next {I : Predicate} (hI : SafeInvariant I)
    {a b : Nat} (h : I a b) :
    ∃ a' b', step (some (a, b)) = some (a', b') ∧ I a' b' := by
  cases hs : step (some (a, b)) with
  | none =>
    have hh := (step_eq_halt_iff a b).1 hs
    exact False.elim (hI.avoids a b h hh.1 hh.2)
  | some p =>
    exact ⟨p.1, p.2, rfl, hI.closed a b p.1 p.2 h hs⟩

/-- Every live output has positive second counter. -/
theorem live_step_positive (a b a' b' : Nat)
    (h : step (some (a, b)) = some (a', b')) : 0 < b' := by
  simp only [step] at h
  repeat (first | split at h | (simp only [Option.some.injEq, Prod.mk.injEq] at h; omega) | cases h)

def potential (a b : Nat) : Nat := 6*a + b

/-- The potential is nondecreasing on every live transition. -/
theorem potential_step_le (a b a' b' : Nat)
    (h : step (some (a, b)) = some (a', b')) :
    potential a b ≤ potential a' b' := by
  simp only [step] at h
  unfold potential
  repeat (first | split at h | (simp only [Option.some.injEq, Prod.mk.injEq] at h; omega) | cases h)

/-- Once the second counter is positive, every live transition strictly
increases the potential, including both reset branches. -/
theorem potential_step_lt (a b a' b' : Nat) (hb : 0 < b)
    (h : step (some (a, b)) = some (a', b')) :
    potential a b < potential a' b' := by
  simp only [step] at h
  unfold potential
  repeat (first | split at h | (simp only [Option.some.injEq, Prod.mk.injEq] at h; omega) | cases h)

/-- A safe invariant has points of arbitrarily large potential from any
positive-second-counter member. -/
theorem safe_potential_growth {I : Predicate} (hI : SafeInvariant I)
    (a b n : Nat) (hi : I a b) (hb : 0 < b) :
    ∃ a' b', I a' b' ∧ 0 < b' ∧ potential a b + n ≤ potential a' b' := by
  induction n with
  | zero => exact ⟨a, b, hi, hb, by omega⟩
  | succ n ih =>
    obtain ⟨c, d, hid, hd, hg⟩ := ih
    obtain ⟨c', d', hs, hi'⟩ := hI.next hid
    have hp := potential_step_lt c d c' d' hd hs
    exact ⟨c', d', hi', live_step_positive c d c' d' hs, by omega⟩

/-- In particular, a nonempty safe invariant cannot be bounded in potential.
This is conditional on a safety invariant, not a nonhalting theorem. -/
theorem safe_potential_unbounded {I : Predicate} (hI : SafeInvariant I)
    (hne : ∃ a b, I a b) (N : Nat) :
    ∃ a b, I a b ∧ N < potential a b := by
  obtain ⟨a, b, hi⟩ := hne
  obtain ⟨c, d, hs, hid⟩ := hI.next hi
  have hd := live_step_positive a b c d hs
  obtain ⟨c', d', hi', _, hp⟩ := safe_potential_growth hI c d (N+1) hid hd
  exact ⟨c', d', hi', by omega⟩

end Autoproofs.LucysMoonlight.Safety
