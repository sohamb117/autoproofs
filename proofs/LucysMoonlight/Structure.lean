import proofs.LucysMoonlight.Proof

/-!
# Structural identities for Lucy's Moonlight

These identities expose the reset map and finite residue precision. They do
not decide the unbounded halting question stated in `Proof.lean`.
-/

namespace Autoproofs.LucysMoonlight

/-- Main-phase recurrence on half the even second counter. -/
def halfStep (n : Nat) : Nat :=
  if n % 3 = 0 then 8 * (n / 3) + 3
  else if n % 3 = 1 then 8 * (n / 3) + 11
  else 8 * (n / 3) + 12

/-- The original second counter stays even throughout a main phase. -/
theorem main_even (n : Nat) : mainStep (2 * n) = 2 * halfStep n := by
  unfold mainStep halfStep
  repeat (first | split | omega)

/-- The first-counter decrement expressed in terms of the half counter. -/
theorem half_cost (n : Nat) :
    mainCost (2 * n) = if n % 3 = 0 then 1 else 2 := by
  unfold mainCost
  repeat (first | split | omega)

/-- At either direct-reset boundary, the new first counter is recovered
from the next point of the universal half-counter orbit. -/
theorem direct_reset (a n : Nat)
    (h : (a = 0 ∧ n % 3 = 0) ∨ (a = 1 ∧ n % 3 = 1)) :
    ∃ a', step (some (a, 2 * n)) = some (a', 8) ∧
      2 * a' + 3 = halfStep n := by
  rcases h with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · have hb : (2 * n) % 3 = 0 := by omega
    refine ⟨2 * ((2 * n) / 3), ?_, ?_⟩
    · simp [step, hb]
    · simp only [halfStep, if_pos hn]
      omega
  · have hb : (2 * n) % 3 = 2 := by omega
    refine ⟨2 * ((2 * n) / 3) + 4, ?_, ?_⟩
    · simp [step, hb]
    · have hn0 : ¬n % 3 = 0 := by omega
      simp only [halfStep, if_neg hn0, if_pos hn]
      omega

/-- Any reset immediately following a zero-phase update has first counter
congruent to 14 modulo 16. This is a necessary condition, not a halting test. -/
theorem zero_reset_residue (b : Nat) (h : zeroStep b % 3 = 0) :
    (2 * (zeroStep b / 3)) % 16 = 14 := by
  unfold zeroStep at *
  omega

/-- The transition and residue restriction for a reset after a zero step. -/
theorem zero_reset (b : Nat) (h : zeroStep b % 3 = 0) :
    ∃ a', step (some (0, zeroStep b)) = some (a', 8) ∧ a' % 16 = 14 := by
  refine ⟨2 * (zeroStep b / 3), ?_, zero_reset_residue b h⟩
  simp [step, h]

/-- Natural-number version of the balanced-ternary normalization.
On the reachable domain `x ≥ 4`, it sends `3q` to `8q` and both `3q ± 1`
to `8q - 1`. The subtraction at the unused input `x = 1` is truncated. -/
def balancedStep (x : Nat) : Nat :=
  if x % 3 = 0 then 8 * (x / 3)
  else if x % 3 = 1 then 8 * (x / 3) - 1
  else 8 * (x / 3) + 7

/-- Translating the half counter by four gives the balanced map. -/
theorem balanced_conjugacy (n : Nat) :
    halfStep n + 4 = balancedStep (n + 4) := by
  unfold halfStep balancedStep
  repeat (first | split | omega)

theorem balanced_zero (q : Nat) : balancedStep (3 * q) = 8 * q := by
  unfold balancedStep
  repeat (first | split | omega)

theorem balanced_plus (q : Nat) : balancedStep (3 * q + 1) = 8 * q - 1 := by
  unfold balancedStep
  repeat (first | split | omega)

theorem balanced_minus (q : Nat) (hq : 1 ≤ q) :
    balancedStep (3 * q - 1) = 8 * q - 1 := by
  unfold balancedStep
  repeat (first | split | omega)

/-- Every normalized main-phase output has one of two octal final digits. -/
theorem balanced_image (n : Nat) :
    balancedStep (n + 4) % 8 = 0 ∨ balancedStep (n + 4) % 8 = 7 := by
  unfold balancedStep
  repeat (first | split | omega)

/-- A contracting inverse on the actual image of the balanced map. -/
def balancedInverse (y : Nat) : Nat :=
  if y % 8 = 0 then 3 * (y / 8)
  else if ((y + 1) / 8) % 8 = 2 ∨ ((y + 1) / 8) % 8 = 5 then
    3 * ((y + 1) / 8) + 1
  else 3 * ((y + 1) / 8) - 1

/-- On actual image states the apparent two-to-one balanced map is reversible. -/
theorem balanced_inverse_roundtrip (x : Nat) (hx : x % 8 = 0 ∨ x % 8 = 7) :
    balancedInverse (balancedStep x) = x := by
  unfold balancedStep
  split
  · unfold balancedInverse
    repeat (first | split | omega)
  · split
    · unfold balancedInverse
      repeat (first | split | omega)
    · unfold balancedInverse
      repeat (first | split | omega)

/-- Two different image states cannot have the same next state. -/
theorem balanced_injective_on_image (x y : Nat)
    (hx : x % 8 = 0 ∨ x % 8 = 7) (hy : y % 8 = 0 ∨ y % 8 = 7)
    (h : balancedStep x = balancedStep y) : x = y := by
  have he := congrArg balancedInverse h
  rw [balanced_inverse_roundtrip x hx, balanced_inverse_roundtrip y hy] at he
  exact he

/-- On image states the first-counter cost can be recovered from the next
normalized counter's last two octal digits. -/
theorem cost_from_successor (n : Nat)
    (hn : (n + 4) % 8 = 0 ∨ (n + 4) % 8 = 7) :
    mainCost (2 * n) =
      if (halfStep n + 4) % 64 = 15 ∨ (halfStep n + 4) % 64 = 39 then 1 else 2 := by
  rw [half_cost]
  unfold halfStep
  repeat (first | split | omega)

/-- One ternary digit of input precision is consumed per main-phase step. -/
theorem halfStep_shift (n t : Nat) :
    halfStep (n + 3 * t) = halfStep n + 8 * t := by
  unfold halfStep
  repeat (first | split | omega)

/-- Iteration of the half-counter recurrence, independent of the first counter. -/
def halfRun : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => halfStep (halfRun k n)

/-- Exact affine dependence on the part of the input above its first `k`
ternary digits. This is a precision identity, not a fast-forward algorithm. -/
theorem halfRun_precision (k n t : Nat) :
    halfRun k (n + 3 ^ k * t) = halfRun k n + 8 ^ k * t := by
  induction k generalizing n t with
  | zero => simp only [halfRun, Nat.pow_zero, Nat.one_mul]
  | succ k ih =>
    calc
      halfRun (k + 1) (n + 3 ^ (k + 1) * t) =
          halfStep (halfRun k (n + 3 ^ k * (3 * t))) := by
        simp only [halfRun, Nat.pow_succ, Nat.mul_assoc]
      _ = halfStep (halfRun k n + 8 ^ k * (3 * t)) := by rw [ih]
      _ = halfStep (halfRun k n + 3 * (8 ^ k * t)) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = halfStep (halfRun k n) + 8 * (8 ^ k * t) := halfStep_shift _ _
      _ = halfRun (k + 1) n + 8 ^ (k + 1) * t := by
        simp only [halfRun, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- Equal input residues modulo `3^(k+1)` give the same residue at step `k`. -/
theorem halfRun_residue_precision (k n t : Nat) :
    halfRun k (n + 3 ^ (k + 1) * t) % 3 = halfRun k n % 3 := by
  have h := halfRun_precision k n (3 * t)
  have he : 8 ^ k * (3 * t) = 3 * (8 ^ k * t) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [← Nat.mul_assoc, ← Nat.pow_succ, he] at h
  rw [h]
  omega

end Autoproofs.LucysMoonlight
