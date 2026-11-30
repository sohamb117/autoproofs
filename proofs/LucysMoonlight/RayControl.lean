import proofs.LucysMoonlight.SafetyCore
import proofs.LucysMoonlight.Structure

/-!
# Arithmetic rays inside hypothetical safety invariants

These results concern predicates closed under the exact macro recurrence and
excluding its halting branch. They do not assert existence of such a predicate
containing the blank start, nor decide the blank machine's behavior.
-/

namespace Autoproofs.LucysMoonlight.Safety

private theorem residue_shift (b p t : Nat) :
    (b + 3*p*t) % 3 = b % 3 := by
  simp only [Nat.mul_assoc]
  omega

private theorem quotient_shift (b p t : Nat) :
    (b + 3*p*t) / 3 = b / 3 + p*t := by
  simp only [Nat.mul_assoc]
  omega

private theorem main_cost_shift (b p t : Nat) :
    mainCost (b + 3*p*t) = mainCost b := by
  unfold mainCost
  rw [residue_shift]

private theorem main_step_shift (b p t : Nat) :
    mainStep (b + 3*p*t) = mainStep b + 8*p*t := by
  simp only [Nat.mul_assoc]
  unfold mainStep
  repeat (first | split | omega)

private theorem zero_step_shift (b p t : Nat) :
    zeroStep (b + 3*p*t) = zeroStep b + 8*p*t := by
  simp only [Nat.mul_assoc]
  unfold zeroStep
  omega

/-- A period prime to three lets a subray select any next residue. -/
theorem vertical_ray_select {I : Predicate} (a b p r : Nat)
    (hp : p % 3 ≠ 0) (hr : r < 3) (h : Ray I a b 0 p) :
    ∃ b', b' % 3 = r ∧ Ray I a b' 0 (3*p) := by
  have hc : b % 3 = r ∨ (b+p) % 3 = r ∨ (b+2*p) % 3 = r := by
    have hp' : p % 3 = 1 ∨ p % 3 = 2 := by omega
    have hb' : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hp' with hp' | hp' <;>
      rcases hb' with hb' | hb' | hb' <;>
      rcases hr' with rfl | rfl | rfl <;> omega
  have ht : ∃ t, t < 3 ∧ (b+p*t) % 3 = r := by
    rcases hc with h0 | h1 | h2
    · exact ⟨0, by decide, by omega⟩
    · exact ⟨1, by decide, by omega⟩
    · exact ⟨2, by decide, by omega⟩
  obtain ⟨t₀, _, ht₀⟩ := ht
  refine ⟨b+p*t₀, ht₀, ?_⟩
  intro t
  have hi := h (t₀+3*t)
  simpa only [Nat.zero_mul, Nat.add_zero, Nat.mul_add, Nat.mul_assoc,
    Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc] using hi

/-- A main transition consumes one factor of three from a vertical period. -/
theorem vertical_ray_main {I : Predicate} (hI : SafeInvariant I)
    (a b p : Nat) (ha : 2 ≤ a) (h : Ray I a b 0 (3*p)) :
    Ray I (a-mainCost b) (mainStep b) 0 (8*p) := by
  intro t
  have hi := h t
  simp only [Nat.zero_mul, Nat.add_zero] at hi ⊢
  have hs := main_step a (b+3*p*t) ha
  rw [main_cost_shift, main_step_shift] at hs
  exact hI.closed a (b+3*p*t) (a-mainCost b) (mainStep b+8*p*t) hi hs

/-- The residue-zero main branch also works when the first counter is one. -/
theorem vertical_ray_cost_one {I : Predicate} (hI : SafeInvariant I)
    (a b p : Nat) (ha : 1 ≤ a) (hb : b % 3 = 0)
    (h : Ray I a b 0 (3*p)) :
    Ray I (a-1) (8*(b/3)+6) 0 (8*p) := by
  intro t
  have hi := h t
  simp only [Nat.zero_mul, Nat.add_zero] at hi ⊢
  have hm : (b+3*p*t) % 3 = 0 := by rw [residue_shift]; exact hb
  apply hI.closed a (b+3*p*t) (a-1) (8*(b/3)+6+8*p*t) hi
  have ha0 : a ≠ 0 := by omega
  simp only [step, if_neg ha0, if_pos hm, quotient_shift]
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- A non-exiting zero update also consumes one factor of three. -/
theorem vertical_ray_zero {I : Predicate} (hI : SafeInvariant I)
    (b p : Nat) (hb : b % 3 ≠ 0) (h : Ray I 0 b 0 (3*p)) :
    Ray I 0 (zeroStep b) 0 (8*p) := by
  intro t
  have hi := h t
  simp only [Nat.zero_mul, Nat.add_zero] at hi ⊢
  have hm : (b+3*p*t) % 3 ≠ 0 := by rw [residue_shift]; exact hb
  have hs : step (some (0, b+3*p*t)) = some (0, zeroStep (b+3*p*t)) := by
    simp only [step, if_pos True.intro, if_neg hm, zeroStep]
  rw [zero_step_shift] at hs
  exact hI.closed 0 (b+3*p*t) 0 (zeroStep b+8*p*t) hi hs

/-- Either reset branch turns a vertical ray into a horizontal one. -/
theorem vertical_ray_reset {I : Predicate} (hI : SafeInvariant I)
    (a b p : Nat)
    (hb : (a = 0 ∧ b % 3 = 0) ∨ (a = 1 ∧ b % 3 = 2))
    (h : Ray I a b 0 (3*p)) :
    ∃ a', Ray I a' 8 (2*p) 0 := by
  rcases hb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · refine ⟨2*(b/3), ?_⟩
    intro t
    have hi := h t
    simp only [Nat.zero_mul, Nat.add_zero] at hi ⊢
    have hm : (b+3*p*t) % 3 = 0 := by rw [residue_shift]; exact hb
    apply hI.closed 0 (b+3*p*t) (2*(b/3)+2*p*t) 8 hi
    simp only [step, if_pos True.intro, if_pos hm, quotient_shift]
    simp only [Nat.mul_add, Nat.mul_assoc]
  · refine ⟨2*(b/3)+4, ?_⟩
    intro t
    have hi := h t
    simp only [Nat.zero_mul, Nat.add_zero] at hi ⊢
    have hm : (b+3*p*t) % 3 = 2 := by rw [residue_shift]; exact hb
    apply hI.closed 1 (b+3*p*t) (2*(b/3)+4+2*p*t) 8 hi
    have hm0 : (b+3*p*t) % 3 ≠ 0 := by omega
    have hm1 : (b+3*p*t) % 3 ≠ 1 := by omega
    simp only [step, if_neg (by decide : ¬(1 : Nat) = 0), if_pos True.intro,
      if_neg hm0, if_neg hm1, quotient_shift]
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem eight_period (u : Nat) (hu : u % 3 ≠ 0) : (8*u) % 3 ≠ 0 := by
  have hh : u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases hh with hh | hh <;> omega

/-- Once the vertical period is prime to three, residue-zero choices reduce
the first counter to one, where a residue-one choice contradicts safety. -/
theorem prime_vertical_ray_forbidden {I : Predicate} (hI : SafeInvariant I)
    (a b u : Nat) (hu : u % 3 ≠ 0) (ha : 1 ≤ a)
    (hr : Ray I a b 0 u) : False := by
  induction a generalizing b u with
  | zero => omega
  | succ a ih =>
    by_cases ha0 : a = 0
    · subst a
      obtain ⟨b', hb', hr'⟩ := vertical_ray_select 1 b u 1 hu (by decide) hr
      have hi := hr' 0
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at hi
      exact hI.avoids 1 b' hi rfl hb'
    · obtain ⟨b', hb', hr'⟩ := vertical_ray_select (a+1) b u 0 hu (by decide) hr
      have hn := vertical_ray_cost_one hI (a+1) b' u (by omega) hb' hr'
      have hn' : Ray I a (8*(b'/3)+6) 0 (8*u) := by simpa using hn
      exact ih (8*(b'/3)+6) (8*u) (eight_period u hu) (by omega) hn'

/-- A vertical ray with `s` factors of three in its period cannot be safe
at first counter at least `2*s+1`. -/
theorem vertical_ray_forbidden {I : Predicate} (hI : SafeInvariant I)
    (s a b u : Nat) (hu : u % 3 ≠ 0) (ha : 2*s+1 ≤ a)
    (hr : Ray I a b 0 (3^s*u)) : False := by
  induction s generalizing a b u with
  | zero =>
    have hr' : Ray I a b 0 u := by simpa only [Nat.pow_zero, Nat.one_mul] using hr
    exact prime_vertical_ray_forbidden hI a b u hu (by omega) hr'
  | succ s ih =>
    have hp : 3^(s+1)*u = 3*(3^s*u) := by
      simp only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hp] at hr
    have hn := vertical_ray_main hI a b (3^s*u) (by omega) hr
    have hpn : 8*(3^s*u) = 3^s*(8*u) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hpn] at hn
    have hc : mainCost b ≤ 2 := by unfold mainCost; split <;> omega
    exact ih (a-mainCost b) (mainStep b) (8*u) (eight_period u hu) (by omega) hn

/-- Every positive integer has a finite power-of-three factor and a remaining
factor prime to three. This elementary factorization needs no valuation API. -/
theorem factor_three_power : ∀ p : Nat, 0 < p →
    ∃ s u : Nat, u % 3 ≠ 0 ∧ p = 3^s*u := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro hp
    by_cases hm : p % 3 = 0
    · have hq : 0 < p/3 := by omega
      have hlt : p/3 < p := by omega
      obtain ⟨s, u, hu, he⟩ := ih (p/3) hlt hq
      refine ⟨s+1, u, hu, ?_⟩
      calc
        p = 3*(p/3) := by omega
        _ = 3*(3^s*u) := by rw [he]
        _ = 3^(s+1)*u := by
          simp only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    · exact ⟨0, p, hm, by simp only [Nat.pow_zero, Nat.one_mul]⟩

/-- For any fixed positive vertical period, a safety predicate has no entire
vertical ray above some finite first-counter threshold. -/
theorem vertical_ray_threshold {I : Predicate} (hI : SafeInvariant I)
    (p : Nat) (hp : 0 < p) :
    ∃ T, ∀ a b, T ≤ a → ¬ Ray I a b 0 p := by
  obtain ⟨s, u, hu, he⟩ := factor_three_power p hp
  refine ⟨2*s+1, ?_⟩
  intro a b ha hr
  rw [he] at hr
  exact vertical_ray_forbidden hI s a b u hu ha hr

private theorem horizontal_from_reset {I : Predicate} (hI : SafeInvariant I)
    (a b p : Nat) (hp : 0 < p)
    (hb : (a = 0 ∧ b % 3 = 0) ∨ (a = 1 ∧ b % 3 = 2))
    (hr : Ray I a b 0 (3*p)) :
    ∃ a' b' v, 0 < v ∧ Ray I a' b' v 0 := by
  obtain ⟨a', h⟩ := vertical_ray_reset hI a b p hb hr
  exact ⟨a', 8, 2*p, by omega, h⟩

/-- Prime-to-three periods allow a sequence of residue-zero subrays,
ending in a reset and hence a positive horizontal ray. -/
theorem prime_vertical_ray_yields_horizontal {I : Predicate} (hI : SafeInvariant I)
    (a b u : Nat) (hu : u % 3 ≠ 0) (hr : Ray I a b 0 u) :
    ∃ a' b' v, 0 < v ∧ Ray I a' b' v 0 := by
  induction a generalizing b u with
  | zero =>
    obtain ⟨b', hb', hr'⟩ := vertical_ray_select 0 b u 0 hu (by decide) hr
    exact horizontal_from_reset hI 0 b' u (by omega) (Or.inl ⟨rfl, hb'⟩) hr'
  | succ a ih =>
    obtain ⟨b', hb', hr'⟩ := vertical_ray_select (a+1) b u 0 hu (by decide) hr
    have hn := vertical_ray_cost_one hI (a+1) b' u (by omega) hb' hr'
    have hn' : Ray I a (8*(b'/3)+6) 0 (8*u) := by simpa using hn
    exact ih (8*(b'/3)+6) (8*u) (eight_period u hu) hn'

/-- Removing the fixed initial factors of three either reaches a reset,
contradicts safety, or reduces to a prime-to-three vertical period. -/
theorem power_vertical_ray_yields_horizontal {I : Predicate} (hI : SafeInvariant I)
    (s a b u : Nat) (hu : u % 3 ≠ 0) (hr : Ray I a b 0 (3^s*u)) :
    ∃ a' b' v, 0 < v ∧ Ray I a' b' v 0 := by
  induction s generalizing a b u with
  | zero =>
    have hr' : Ray I a b 0 u := by simpa only [Nat.pow_zero, Nat.one_mul] using hr
    exact prime_vertical_ray_yields_horizontal hI a b u hu hr'
  | succ s ih =>
    have hp : 3^(s+1)*u = 3*(3^s*u) := by
      simp only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hp] at hr
    have hpn : 8*(3^s*u) = 3^s*(8*u) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hpos : 0 < 3^s*u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    by_cases ha0 : a = 0
    · subst a
      by_cases hb0 : b % 3 = 0
      · exact horizontal_from_reset hI 0 b (3^s*u) hpos (Or.inl ⟨rfl, hb0⟩) hr
      · have hn := vertical_ray_zero hI b (3^s*u) hb0 hr
        rw [hpn] at hn
        exact ih 0 (zeroStep b) (8*u) (eight_period u hu) hn
    · by_cases ha1 : a = 1
      · subst a
        by_cases hb0 : b % 3 = 0
        · have hn := vertical_ray_cost_one hI 1 b (3^s*u) (by decide) hb0 hr
          rw [hpn] at hn
          exact ih 0 (8*(b/3)+6) (8*u) (eight_period u hu) hn
        · by_cases hb1 : b % 3 = 1
          · have hi := hr 0
            simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at hi
            exact False.elim (hI.avoids 1 b hi rfl hb1)
          · exact horizontal_from_reset hI 1 b (3^s*u) hpos
              (Or.inr ⟨rfl, by omega⟩) hr
      · have hn := vertical_ray_main hI a b (3^s*u) (by omega) hr
        rw [hpn] at hn
        exact ih (a-mainCost b) (mainStep b) (8*u) (eight_period u hu) hn

/-- Every positive-period vertical ray in a safety invariant supplies a
positive-period horizontal ray. No zero-loop termination is assumed. -/
theorem vertical_ray_yields_horizontal {I : Predicate} (hI : SafeInvariant I)
    (a b p : Nat) (hp : 0 < p) (hr : Ray I a b 0 p) :
    ∃ a' b' u, 0 < u ∧ Ray I a' b' u 0 := by
  obtain ⟨s, u, hu, he⟩ := factor_three_power p hp
  rw [he] at hr
  exact power_vertical_ray_yields_horizontal hI s a b u hu hr

end Autoproofs.LucysMoonlight.Safety
