import proofs.LucysMoonlight.Structure

/-!
# Exact coupling of zero-phase dynamics and main-phase cost-two runs

The identities below concern the published arithmetic recurrence. They do not
prove that a zero phase terminates or that the blank-tape machine halts.
-/

namespace Autoproofs.LucysMoonlight

/-- The additive-free zero-phase update after writing `b = 8*y - 3`. -/
def normalizedZeroStep (y : Nat) : Nat := 8 * y / 3

/-- The normalized zero-phase coordinate agrees with the original update.
The lower bound excludes truncated natural subtraction at small inputs. -/
theorem normalized_zero_step (y : Nat) (hy : 1 ≤ y) :
    zeroStep (8 * y - 3) = 8 * normalizedZeroStep y - 3 := by
  unfold zeroStep normalizedZeroStep
  omega

/-- Normalization preserves exactly the zero-phase exit condition. -/
theorem normalized_zero_exit (y : Nat) (hy : 1 ≤ y) :
    (8 * y - 3) % 3 = 0 ↔ y % 3 = 0 := by
  omega

/-- Away from the zero-phase exit, the balanced main map is an affine copy
of the normalized zero map. -/
theorem zero_main_coupling (y : Nat) (hy : 1 ≤ y) (hr : y % 3 ≠ 0) :
    balancedStep (5 * y - 2) = 5 * normalizedZeroStep y - 2 := by
  unfold balancedStep normalizedZeroStep
  repeat (first | split | omega)

/-- At the zero-phase exit the balanced main map breaks the coupling by
exactly seven. This branch is a cost-one main transition. -/
theorem zero_main_coupling_exit (y : Nat) (hy : 1 ≤ y) (hr : y % 3 = 0) :
    balancedStep (5 * y - 2) + 7 = 5 * normalizedZeroStep y - 2 := by
  unfold balancedStep normalizedZeroStep
  repeat (first | split | omega)

/-- For `y ≥ 2`, the embedded balanced coordinate is a genuine nonnegative
half-counter: `n = (5*y - 2) - 4 = 5*y - 6`. -/
theorem zero_main_cost (y : Nat) (hy : 2 ≤ y) :
    mainCost (2 * (5 * y - 6)) = if y % 3 = 0 then 1 else 2 := by
  unfold mainCost
  repeat (first | split | omega)

/-- Full arithmetic-state correspondence for a main cost-two step.
Both coordinate bounds matter: the first avoids the boundary rules, and
the second avoids truncated subtraction in the embedded half-counter. -/
theorem zero_main_state (a y : Nat) (ha : 2 ≤ a) (hy : 2 ≤ y)
    (hr : y % 3 ≠ 0) :
    step (some (a, 2 * (5 * y - 6))) =
      some (a - 2, 2 * (5 * normalizedZeroStep y - 6)) := by
  have hhalf : halfStep (5 * y - 6) = 5 * normalizedZeroStep y - 6 := by
    have h := balanced_conjugacy (5 * y - 6)
    have he : 5 * y - 6 + 4 = 5 * y - 2 := by omega
    rw [he, zero_main_coupling y (by omega) hr] at h
    unfold normalizedZeroStep at *
    omega
  rw [main_step a (2 * (5 * y - 6)) ha, zero_main_cost y hy,
    if_neg hr, main_even, hhalf]

/-- A cost-one event changes the balanced counter's class modulo five by
minus two; every cost-two event preserves that class. -/
theorem balanced_mod_five (x : Nat) (hx : 4 ≤ x) :
    (balancedStep x + 2 * (if x % 3 = 1 then 1 else 0)) % 5 = x % 5 := by
  unfold balancedStep
  repeat (first | split | omega)

/-- Within a fixed class modulo five, a cost-two run follows a shifted
zero-phase map. The excluded residue is exactly the cost-one event. -/
theorem class_cost_two_step (y s : Nat)
    (hr : (5 * y + s) % 3 ≠ 1) :
    balancedStep (5 * y + s) = 5 * ((8 * y + s + 2) / 3) + s := by
  unfold balancedStep
  repeat (first | split | omega)

/-- The exact transition to the next class at a cost-one event. Returning
to a class after five such events does not remove the intervening floors. -/
theorem class_cost_one_step (y s : Nat) (hy : 1 ≤ y) (hs : s < 5)
    (hr : (5 * y + s) % 3 = 1) :
    balancedStep (5 * y + s) =
      5 * ((8 * y + s - 1) / 3 - (if s < 2 then 1 else 0)) + (s + 3) % 5 := by
  unfold balancedStep
  repeat (first | split | omega)

end Autoproofs.LucysMoonlight
