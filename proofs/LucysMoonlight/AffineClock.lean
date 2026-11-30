import proofs.LucysMoonlight.Structure

/-!
# Classification of constant-increment affine modular main-phase clocks

For the normalized counter `x = b/2 + 4`, consider `L(a,x) = α*a + β*x`
with a constant increment `c` modulo an integer modulus `M`. Four main
transitions on the actual blank orbit already force

  M ∣ 5*β,   M ∣ α - 2*β,   M ∣ c + 4*β.

Conversely these conditions give such a clock on every even-second-counter
main transition whose exact decrement fits the remaining first counter.
Thus these affine clocks are precisely the old clock modulo five and its
images. In particular every affine clock modulo two is trivial. The theorem
does not constrain nonlinear invariants or claim a clock across resets.
No positivity assumption on `M` is needed for the divisibility statements.
-/

namespace Autoproofs.LucysMoonlight

/-- Four integer divisibility constraints force the three clock coefficients.
The two differences 25*β and 90*β give 5*β by Bézout's identity. -/
theorem affine_clock_divisibility (M α β c : Int)
    (h15 : M ∣ 15*β - 2*α - c)
    (h40 : M ∣ 40*β - 2*α - c)
    (h105 : M ∣ 105*β - 2*α - c)
    (h743 : M ∣ 743*β - α - c) :
    M ∣ 5*β ∧ M ∣ α - 2*β ∧ M ∣ c + 4*β := by
  have h25 := Int.dvd_sub h40 h15
  have h90 := Int.dvd_sub h105 h15
  have e25 : (40*β - 2*α - c) - (15*β - 2*α - c) = 25*β := by omega
  have e90 : (105*β - 2*α - c) - (15*β - 2*α - c) = 90*β := by omega
  rw [e25] at h25
  rw [e90] at h90
  have h5 := Int.dvd_sub
    (Int.dvd_trans h90 (Int.dvd_mul_left 2 (90*β)))
    (Int.dvd_trans h25 (Int.dvd_mul_left 7 (25*β)))
  have e5 : 2*(90*β) - 7*(25*β) = 5*β := by omega
  rw [e5] at h5
  have hα := Int.dvd_sub (Int.dvd_sub h743 h15)
    (Int.dvd_trans h5 (Int.dvd_mul_left 146 (5*β)))
  have eα : ((743*β - α - c) - (15*β - 2*α - c)) - 146*(5*β) =
      α - 2*β := by omega
  rw [eα] at hα
  have hc := Int.dvd_sub
    (Int.dvd_trans h5 (Int.dvd_mul_left 3 (5*β)))
    (Int.dvd_add h15 (Int.dvd_trans hα (Int.dvd_mul_left 2 (α - 2*β))))
  have ec : 3*(5*β) - ((15*β - 2*α - c) + 2*(α - 2*β)) = c + 4*β := by omega
  rw [ec] at hc
  exact ⟨h5, hα, hc⟩

/-- The integer algebra underlying sufficiency, separated from the dynamics. -/
theorem affine_clock_increment (M α β c a x a' x' q δ : Int)
    (h5 : M ∣ 5*β) (hα : M ∣ α - 2*β) (hc : M ∣ c + 4*β)
    (ha : a' = a - δ) (hx : x' = x + 5*q + 2*δ - 4) :
    M ∣ (α*a' + β*x') - (α*a + β*x) - c := by
  have h := Int.dvd_sub
    (Int.dvd_sub (Int.dvd_trans h5 (Int.dvd_mul_left q (5*β)))
      (Int.dvd_trans hα (Int.dvd_mul_left δ (α - 2*β)))) hc
  have he : (α*a' + β*x') - (α*a + β*x) - c =
      q*(5*β) - δ*(α - 2*β) - (c + 4*β) := by
    rw [ha, hx]
    simp only [Int.mul_add, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  rw [he]
  exact h

/-- An affine value on the even-second-counter main phase. A constant
additional offset would cancel from every increment. -/
def affineClockValue (α β : Int) (a b : Nat) : Int :=
  α * (a : Int) + β * ((b / 2 + 4 : Nat) : Int)

/-- A necessary restriction of any constant-increment main clock: it holds
on the reachable even main states with first counter at least two.
No assertion about boundary transitions or resets is included. -/
def ReachableMainClock (M α β c : Int) : Prop :=
  ∀ k a b a' b' : Nat, 2 ≤ a → b % 2 = 0 →
    run k (some (0, 0)) = some (a, b) →
    step (some (a, b)) = some (a', b') →
    M ∣ affineClockValue α β a' b' - affineClockValue α β a b - c

/-- The relevant consecutive states of the actual blank arithmetic prefix. -/
theorem affine_clock_blank_prefix :
    run 3 (some (0, 0)) = some (14, 8) ∧
    run 4 (some (0, 0)) = some (12, 38) ∧
    run 5 (some (0, 0)) = some (10, 118) ∧
    run 6 (some (0, 0)) = some (8, 328) ∧
    run 7 (some (0, 0)) = some (6, 888) ∧
    run 8 (some (0, 0)) = some (5, 2374) := by
  decide +kernel

/-- Four reachable edges suffice; the cost-one edge is the fifth main edge,
at blank macro index seven, rather than the fourth consecutive edge. -/
theorem reachable_main_clock_necessary (M α β c : Int)
    (h : ReachableMainClock M α β c) :
    M ∣ 5*β ∧ M ∣ α - 2*β ∧ M ∣ c + 4*β := by
  have h15 := h 3 14 8 12 38 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have h40 := h 4 12 38 10 118 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have h105 := h 5 10 118 8 328 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have h743 := h 7 6 888 5 2374 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have e15 : affineClockValue α β 12 38 - affineClockValue α β 14 8 - c =
      15*β - 2*α - c := by unfold affineClockValue; omega
  have e40 : affineClockValue α β 10 118 - affineClockValue α β 12 38 - c =
      40*β - 2*α - c := by unfold affineClockValue; omega
  have e105 : affineClockValue α β 8 328 - affineClockValue α β 10 118 - c =
      105*β - 2*α - c := by unfold affineClockValue; omega
  have e743 : affineClockValue α β 5 2374 - affineClockValue α β 6 888 - c =
      743*β - α - c := by unfold affineClockValue; omega
  rw [e15] at h15
  rw [e40] at h40
  rw [e105] at h105
  rw [e743] at h743
  exact affine_clock_divisibility M α β c h15 h40 h105 h743

/-- In normalized coordinates the rounded quotient is `(x+1)/3`.
Here `x=n+4`, so this is `(n+5)/3`, not `x/3`. -/
theorem halfStep_clock_increment (n : Nat) :
    ((halfStep n : Nat) : Int) + 4 =
      ((n + 4 : Nat) : Int) + 5 * (((n+5)/3 : Nat) : Int) +
        2 * ((mainCost (2*n) : Nat) : Int) - 4 := by
  rw [half_cost]
  unfold halfStep
  repeat (first | split | omega)

/-- The three coefficient conditions suffice even without a reachability
assumption: this is a statement about one actual even main transition. -/
theorem main_clock_sufficient (M α β c : Int)
    (h5 : M ∣ 5*β) (hα : M ∣ α - 2*β) (hc : M ∣ c + 4*β)
    (a n : Nat) (ha : mainCost (2*n) ≤ a) :
    M ∣ affineClockValue α β (a - mainCost (2*n)) (mainStep (2*n)) -
      affineClockValue α β a (2*n) - c := by
  unfold affineClockValue
  rw [main_even]
  have hd : 2 * halfStep n / 2 + 4 = halfStep n + 4 := by omega
  have hn : 2 * n / 2 + 4 = n + 4 := by omega
  rw [hd, hn]
  apply affine_clock_increment M α β c (a : Int) ((n+4 : Nat) : Int)
    (((a-mainCost (2*n) : Nat)) : Int) ((halfStep n + 4 : Nat) : Int)
    (((n+5)/3 : Nat) : Int) ((mainCost (2*n) : Nat) : Int) h5 hα hc
  · omega
  · have hg := halfStep_clock_increment n
    omega

/-- Exact characterization of reachable constant-increment affine clocks.
It includes modulus zero and negative moduli as divisibility statements. -/
theorem reachable_main_clock_iff (M α β c : Int) :
    ReachableMainClock M α β c ↔
      M ∣ 5*β ∧ M ∣ α - 2*β ∧ M ∣ c + 4*β := by
  constructor
  · exact reachable_main_clock_necessary M α β c
  · intro ⟨h5, hα, hc⟩ k a b a' b' ha hb _hreach hs
    obtain ⟨n, rfl⟩ : ∃ n, b = 2*n := ⟨b/2, by omega⟩
    have hm := main_step a (2*n) ha
    rw [hs] at hm
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact main_clock_sufficient M α β c h5 hα hc a n
      (by unfold mainCost; split <;> omega)

/-- In particular there is no nontrivial affine parity clock on these
reachable main steps. This says nothing about nonlinear parity invariants. -/
theorem reachable_affine_parity_clock_trivial (α β c : Int)
    (h : ReachableMainClock 2 α β c) : 2 ∣ α ∧ 2 ∣ β ∧ 2 ∣ c := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ :=
    reachable_main_clock_necessary 2 α β c h
  exact ⟨⟨α/2, by omega⟩, ⟨β/2, by omega⟩, ⟨c/2, by omega⟩⟩

/-- A constant affine modular invariant is trivial for every integer modulus,
already on this small subset of reachable main transitions. -/
theorem reachable_affine_invariant_trivial (M α β : Int)
    (h : ReachableMainClock M α β 0) : M ∣ α ∧ M ∣ β := by
  obtain ⟨h5, hα, h4⟩ := reachable_main_clock_necessary M α β 0 h
  have hβ := Int.dvd_sub h5 h4
  have eβ : 5*β - (0 + 4*β) = β := by omega
  rw [eβ] at hβ
  have ha := Int.dvd_add hα (Int.dvd_trans hβ (Int.dvd_mul_left 2 β))
  have ea : (α - 2*β) + 2*β = α := by omega
  rw [ea] at ha
  exact ⟨ha, hβ⟩

end Autoproofs.LucysMoonlight
