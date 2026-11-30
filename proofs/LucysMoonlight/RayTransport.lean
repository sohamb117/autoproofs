import proofs.LucysMoonlight.SafetyCore
import proofs.LucysMoonlight.Structure

/-!
# Exact transport of arithmetic rays through a main phase

These conditional statements apply to any safety invariant. They do not
assert that such an invariant contains the blank start. The first-counter
bound makes every transition in the prefix a main-phase transition.
-/

namespace Autoproofs.LucysMoonlight.Safety

/-- The unrestricted full second-counter main recurrence. -/
def mainRun : Nat → Nat → Nat
  | 0, b => b
  | k + 1, b => mainStep (mainRun k b)

/-- Total first-counter cost of an unrestricted main prefix. -/
def mainSpent : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, b => mainSpent k b + mainCost (mainRun k b)

theorem mainCost_le_two (b : Nat) : mainCost b ≤ 2 := by
  unfold mainCost
  split <;> omega

theorem mainSpent_le (k b : Nat) : mainSpent k b ≤ 2 * k := by
  induction k with
  | zero => simp [mainSpent]
  | succ k ih =>
    have hc := mainCost_le_two (mainRun k b)
    simp only [mainSpent]
    omega

theorem mainStep_shift (b t : Nat) :
    mainStep (b + 3*t) = mainStep b + 8*t := by
  unfold mainStep
  repeat (first | split | omega)

theorem mainCost_shift (b t : Nat) :
    mainCost (b + 3*t) = mainCost b := by
  unfold mainCost
  repeat (first | split | omega)

/-- A prefix of length `k` consumes only the first `k` ternary digits.
The higher part is transported with the exact factor `8^k`. -/
theorem mainRun_precision (k b t : Nat) :
    mainRun k (b + 3 ^ k * t) = mainRun k b + 8 ^ k * t := by
  induction k generalizing b t with
  | zero => simp only [mainRun, Nat.pow_zero, Nat.one_mul]
  | succ k ih =>
    calc
      mainRun (k + 1) (b + 3 ^ (k + 1) * t) =
          mainStep (mainRun k (b + 3 ^ k * (3*t))) := by
        simp only [mainRun, Nat.pow_succ, Nat.mul_assoc]
      _ = mainStep (mainRun k b + 8 ^ k * (3*t)) := by rw [ih]
      _ = mainStep (mainRun k b + 3 * (8 ^ k * t)) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = mainStep (mainRun k b) + 8 * (8 ^ k * t) := mainStep_shift _ _
      _ = mainRun (k + 1) b + 8 ^ (k + 1) * t := by
        simp only [mainRun, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- The same finite precision fixes the entire prefix cost, not just its
second-counter endpoint. -/
theorem mainSpent_precision (k b t : Nat) :
    mainSpent k (b + 3 ^ k * t) = mainSpent k b := by
  induction k generalizing b t with
  | zero => rfl
  | succ k ih =>
    have he : 3 ^ (k + 1) * t = 3 ^ k * (3*t) := by
      simp only [Nat.pow_succ, Nat.mul_assoc]
    simp only [mainSpent, he, ih, mainRun_precision]
    have ht : 8 ^ k * (3*t) = 3 * (8 ^ k * t) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [ht, mainCost_shift]

/-- Exact connection between unrestricted prefix arithmetic and the full
macro recurrence, under a sufficient first-counter budget. -/
theorem run_main_prefix (k a b : Nat) (ha : 2*k ≤ a) :
    run k (some (a,b)) = some (a - mainSpent k b, mainRun k b) := by
  induction k with
  | zero => simp [run, mainSpent, mainRun]
  | succ k ih =>
    have hc := mainSpent_le k b
    have he := ih (by omega)
    rw [run_add, he]
    have hs := main_step (a - mainSpent k b) (mainRun k b) (by omega)
    simp only [run, hs, mainSpent, mainRun]
    congr 2
    omega

/-- Every sufficiently funded main prefix remains in an inductive
invariant; this uses closure only. -/
theorem main_prefix_mem {I : Predicate} (hI : SafeInvariant I)
    (k a b : Nat) (hi : I a b) (ha : 2*k ≤ a) :
    I (a - mainSpent k b) (mainRun k b) := by
  induction k with
  | zero => simpa [mainSpent, mainRun] using hi
  | succ k ih =>
    have hc := mainSpent_le k b
    have hi' := ih (by omega)
    have hs := main_step (a - mainSpent k b) (mainRun k b) (by omega)
    have hout := hI.closed _ _ _ _ hi' hs
    have he : a - mainSpent k b - mainCost (mainRun k b) =
        a - (mainSpent k b + mainCost (mainRun k b)) := by omega
    simpa only [mainSpent, mainRun, he] using hout

/-- Transport an entire funded ray. The input vertical period contains
`3^k`, which fixes all branch choices along the prefix. -/
theorem funded_ray_transport {I : Predicate} (hI : SafeInvariant I)
    (k a b u v : Nat) (hr : Ray I a b u (3 ^ k * v))
    (ha : 2*k ≤ a) :
    Ray I (a - mainSpent k b) (mainRun k b) u (8 ^ k * v) := by
  intro t
  have hi := main_prefix_mem hI k (a + u*t) (b + (3 ^ k*v)*t)
    (hr t) (by omega)
  rw [Nat.mul_assoc, mainSpent_precision, mainRun_precision] at hi
  have hc : mainSpent k b ≤ a := Nat.le_trans (mainSpent_le k b) ha
  have he : a + u*t - mainSpent k b = a - mainSpent k b + u*t := by omega
  simpa only [he, Nat.mul_assoc] using hi

/-- Restrict a ray to every `3^k`-th parameter after a sufficiently large
finite tail. The resulting image has direction `(3^k*u, 8^k*v)`.
The conclusion also holds for horizontal rays (`v=0`). -/
theorem mixed_ray_transport {I : Predicate} (hI : SafeInvariant I)
    {a b u v : Nat} (hr : Ray I a b u v) (hu : 0 < u) (k : Nat) :
    ∃ a' b', Ray I a' b' (3 ^ k * u) (8 ^ k * v) := by
  have hu1 : 1 ≤ u := hu
  have ha : 2*k ≤ a + u*(2*k) := by
    have h := Nat.mul_le_mul_right (2*k) hu1
    omega
  have ht : Ray I (a + u*(2*k)) (b + v*(2*k))
      (3 ^ k*u) (3 ^ k*v) := by
    intro t
    have hi := hr (2*k + 3 ^ k*t)
    simpa only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using hi
  exact ⟨a + u*(2*k) - mainSpent k (b + v*(2*k)),
    mainRun k (b + v*(2*k)),
    funded_ray_transport hI k _ _ _ _ ht ha⟩

theorem mainStep_strict_growth (b : Nat) : b < mainStep b := by
  unfold mainStep
  repeat (first | split | omega)

theorem mainRun_growth (k b : Nat) : b + k ≤ mainRun k b := by
  induction k with
  | zero => simp [mainRun]
  | succ k ih =>
    have hg := mainStep_strict_growth (mainRun k b)
    simp only [mainRun]
    omega

/-- A horizontal ray gives horizontal rays at arbitrarily large heights.
The horizontal period is unchanged. -/
theorem horizontal_unbounded_height {I : Predicate} (hI : SafeInvariant I)
    {a b u : Nat} (hr : Ray I a b u 0) (hu : 0 < u) (B : Nat) :
    ∃ a' b', B < b' ∧ Ray I a' b' u 0 := by
  let k := B+1
  have ha : 2*k ≤ a + u*(2*k) := by
    have h := Nat.mul_le_mul_right (2*k) hu
    omega
  have ht : Ray I (a + u*(2*k)) b u (3 ^ k*0) := by
    intro t
    have hi := hr (2*k+t)
    simpa only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.mul_add,
      Nat.add_assoc] using hi
  have hout := funded_ray_transport hI k (a + u*(2*k)) b u 0 ht ha
  refine ⟨a + u*(2*k) - mainSpent k b, mainRun k b, ?_, ?_⟩
  · change B < mainRun (B+1) b
    have hg := mainRun_growth (B+1) b
    omega
  · simpa only [Nat.mul_zero] using hout

end Autoproofs.LucysMoonlight.Safety
