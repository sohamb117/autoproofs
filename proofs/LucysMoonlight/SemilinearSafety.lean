import proofs.LucysMoonlight.RayTransport
import proofs.LucysMoonlight.RayControl

/-!
# Finite semilinear geometry for safety invariants

Linear components are given by a base and a finite list of natural-number
periods. `PeriodSum` describes their additive monoid without coefficients
or finite-set infrastructure. The final theorem excludes every nonempty
semilinear inductive safety invariant for the exact recurrence. It does
not assert either halting or nonhalting of the blank trajectory.
-/

namespace Autoproofs.LucysMoonlight.Safety

inductive PeriodSum (periods : List (Nat × Nat)) : Nat → Nat → Prop where
  | zero : PeriodSum periods 0 0
  | add {u v a b : Nat} : (u,v) ∈ periods → PeriodSum periods a b →
      PeriodSum periods (u+a) (v+b)

structure LinearComponent where
  baseA : Nat
  baseB : Nat
  periods : List (Nat × Nat)

def LinearComponent.Contains (c : LinearComponent) (a b : Nat) : Prop :=
  ∃ u v, PeriodSum c.periods u v ∧ a = c.baseA+u ∧ b = c.baseB+v

def RepresentedBy (I : Predicate) (cs : List LinearComponent) : Prop :=
  ∀ a b, I a b ↔ ∃ c, c ∈ cs ∧ c.Contains a b

/-- The usual finite-union definition of a semilinear subset of `Nat²`. -/
def Semilinear (I : Predicate) : Prop := ∃ cs, RepresentedBy I cs

theorem PeriodSum.single {ps : List (Nat × Nat)} {u v : Nat}
    (h : (u,v) ∈ ps) : PeriodSum ps u v := by
  simpa using PeriodSum.add h (PeriodSum.zero (periods := ps))

theorem PeriodSum.combine {ps : List (Nat × Nat)} {a b c d : Nat}
    (h : PeriodSum ps a b) (h' : PeriodSum ps c d) :
    PeriodSum ps (a+c) (b+d) := by
  induction h with
  | zero => simpa using h'
  | add hm hs ih => simpa [Nat.add_assoc] using PeriodSum.add hm ih

theorem PeriodSum.multiple {ps : List (Nat × Nat)} {u v : Nat}
    (h : PeriodSum ps u v) (t : Nat) : PeriodSum ps (u*t) (v*t) := by
  induction t with
  | zero => simpa using PeriodSum.zero (periods := ps)
  | succ t ih =>
    simpa [Nat.mul_succ, Nat.add_comm] using h.combine ih

theorem component_subset {I : Predicate} {cs : List LinearComponent}
    (hr : RepresentedBy I cs) {c : LinearComponent} (hc : c ∈ cs)
    {a b : Nat} (h : c.Contains a b) : I a b :=
  (hr a b).2 ⟨c, hc, h⟩

theorem component_ray {I : Predicate} {cs : List LinearComponent}
    (hr : RepresentedBy I cs) {c : LinearComponent} (hc : c ∈ cs)
    {a b u v : Nat} (hbase : PeriodSum c.periods a b)
    (hperiod : PeriodSum c.periods u v) :
    Ray I (c.baseA+a) (c.baseB+b) u v := by
  intro t
  apply component_subset hr hc
  refine ⟨a+u*t, b+v*t, hbase.combine (hperiod.multiple t), ?_, ?_⟩ <;>
    simp [Nat.add_assoc]

theorem component_period_ray {I : Predicate} {cs : List LinearComponent}
    (hr : RepresentedBy I cs) {c : LinearComponent} (hc : c ∈ cs)
    {u v : Nat} (hp : (u,v) ∈ c.periods) : Ray I c.baseA c.baseB u v := by
  simpa using component_ray hr hc PeriodSum.zero (PeriodSum.single hp)

private theorem finite_bound {α : Type} (xs : List α) (f : α → Nat) :
    ∃ N, ∀ x, x ∈ xs → f x ≤ N := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨f x+N, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := hN y hy; omega

theorem PeriodSum.linear_bound {ps : List (Nat × Nat)} {C a b : Nat}
    (hperiods : ∀ u v, (u,v) ∈ ps → v ≤ C*u)
    (h : PeriodSum ps a b) : b ≤ C*a := by
  induction h with
  | zero => simp
  | @add u v a b hm hs ih =>
    have hp := hperiods u v hm
    simp only [Nat.mul_add]
    omega

theorem PeriodSum.first_zero {ps : List (Nat × Nat)} {a b : Nat}
    (hperiods : ∀ u v, (u,v) ∈ ps → u = 0)
    (h : PeriodSum ps a b) : a = 0 := by
  induction h with
  | zero => rfl
  | @add u v a b hm hs ih => have := hperiods u v hm; omega

theorem PeriodSum.second_zero {ps : List (Nat × Nat)} {a b : Nat}
    (hperiods : ∀ u v, (u,v) ∈ ps → v = 0)
    (h : PeriodSum ps a b) : b = 0 := by
  induction h with
  | zero => rfl
  | @add u v a b hm hs ih => have := hperiods u v hm; omega

def NoVerticalMix (ps : List (Nat × Nat)) : Prop :=
  ∀ u v p, (u,v) ∈ ps → 0 < u → (0,p) ∈ ps → 0 < p → False

theorem component_cone_bound (c : LinearComponent)
    (h : NoVerticalMix c.periods) :
    ∃ A C D, ∀ a b, c.Contains a b → a ≤ A ∨ b ≤ C*a+D := by
  classical
  by_cases hp : ∃ u v, (u,v) ∈ c.periods ∧ 0 < u
  · obtain ⟨u, v, hm, hu⟩ := hp
    obtain ⟨C, hC⟩ := finite_bound c.periods Prod.snd
    have hper : ∀ x y, (x,y) ∈ c.periods → y ≤ C*x := by
      intro x y hxy
      by_cases hx : x = 0
      · subst x
        have hy : y = 0 := by
          by_cases hh : y = 0
          · exact hh
          · exact False.elim (h u v y hm hu hxy (by omega))
        simp [hy]
      · have hxyC := hC (x,y) hxy
        have hmul := Nat.le_mul_of_pos_right C (show 0 < x by omega)
        exact Nat.le_trans hxyC hmul
    refine ⟨0, C, c.baseB, ?_⟩
    intro a b hab
    obtain ⟨x, y, hs, rfl, rfl⟩ := hab
    right
    have hh := hs.linear_bound hper
    have hm := Nat.mul_le_mul_left C (show x ≤ c.baseA+x by omega)
    omega
  · refine ⟨c.baseA, 0, 0, ?_⟩
    intro a b hab
    obtain ⟨x, y, hs, rfl, rfl⟩ := hab
    have hx : x = 0 := hs.first_zero (by
      intro u v huv
      by_cases hu : u = 0
      · exact hu
      · exact False.elim (hp ⟨u, v, huv, by omega⟩))
    left
    omega

theorem components_cone_bound (cs : List LinearComponent)
    (h : ∀ c, c ∈ cs → NoVerticalMix c.periods) :
    ∃ A C D, ∀ c, c ∈ cs → ∀ a b, c.Contains a b →
      a ≤ A ∨ b ≤ C*a+D := by
  induction cs with
  | nil => exact ⟨0, 0, 0, by simp⟩
  | cons c cs ih =>
    obtain ⟨A₁, C₁, D₁, h₁⟩ := component_cone_bound c (h c (by simp))
    obtain ⟨A₂, C₂, D₂, h₂⟩ := ih (by intro d hd; exact h d (by simp [hd]))
    refine ⟨A₁+A₂, C₁+C₂, D₁+D₂, ?_⟩
    intro d hd a b hab
    rcases List.mem_cons.mp hd with rfl | hd
    · rcases h₁ a b hab with ha | hb
      · left; omega
      · right; simp only [Nat.add_mul]; omega
    · rcases h₂ d hd a b hab with ha | hb
      · left; omega
      · right; simp only [Nat.add_mul]; omega

theorem semilinear_cone_bound {I : Predicate} {cs : List LinearComponent}
    (hr : RepresentedBy I cs)
    (h : ∀ c, c ∈ cs → NoVerticalMix c.periods) :
    ∃ A C D, ∀ a b, I a b → a ≤ A ∨ b ≤ C*a+D := by
  obtain ⟨A, C, D, hb⟩ := components_cone_bound cs h
  refine ⟨A, C, D, ?_⟩
  intro a b hi
  obtain ⟨c, hc, hab⟩ := (hr a b).1 hi
  exact hb c hc a b hab

private theorem powers_stretch (k : Nat) : (k+1)*3^k ≤ 8^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hc : (k+2)*3 ≤ 8*(k+1) := by omega
    have h₁ := Nat.mul_le_mul_right (3^k) hc
    have h₂ := Nat.mul_le_mul_left 8 ih
    have h₂' : 8*(k+1)*3^k ≤ 8*8^k := by simpa [Nat.mul_assoc] using h₂
    simp only [Nat.pow_succ]
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.le_trans h₁ h₂'

/-- A mixed ray and its exact main images exceed every fixed linear cone. -/
theorem mixed_ray_exceeds_bound {I : Predicate} (hI : SafeInvariant I)
    {a b u v : Nat} (hr : Ray I a b u v) (hu : 0 < u) (hv : 0 < v)
    (A C D : Nat) : ∃ a' b', I a' b' ∧ A < a' ∧ C*a'+D < b' := by
  let k := C*u
  obtain ⟨a', b', ht⟩ := mixed_ray_transport hI hr hu k
  have hp : 0 < 3^k := Nat.pow_pos (by decide)
  have hup : 0 < 3^k*u := Nat.mul_pos hp hu
  have hs : C*(3^k*u) < 8^k*v := by
    have h₁ := Nat.mul_lt_mul_of_pos_right (show k < k+1 by omega) hp
    have h₂ := powers_stretch k
    have h₃ := Nat.le_mul_of_pos_right (8^k) hv
    have h₄ : k*3^k < 8^k*v := Nat.lt_of_lt_of_le h₁ (Nat.le_trans h₂ h₃)
    simpa [k, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h₄
  let t := A+C*a'+D+1
  refine ⟨a'+(3^k*u)*t, b'+(8^k*v)*t, ht t, ?_, ?_⟩
  · have hh := Nat.le_mul_of_pos_left t hup
    dsimp [t] at *
    omega
  · have hh := Nat.mul_le_mul_right t (show C*(3^k*u)+1 ≤ 8^k*v by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hh
    simp only [Nat.mul_add, Nat.mul_assoc]
    simp only [Nat.mul_assoc] at hh
    dsimp [t] at *
    omega

theorem components_no_vertical_mix {I : Predicate} {cs : List LinearComponent}
    (hr : RepresentedBy I cs)
    (hv : ∀ p, 0 < p → ∃ T, ∀ a b, T ≤ a → ¬ Ray I a b 0 p) :
    ∀ c, c ∈ cs → NoVerticalMix c.periods := by
  intro c hc u v p huv hu hp hpp
  obtain ⟨T, hT⟩ := hv p hpp
  have hb := (PeriodSum.single huv).multiple T
  have hray := component_ray hr hc hb (PeriodSum.single hp)
  have ha := Nat.le_mul_of_pos_left T hu
  exact hT (c.baseA+u*T) (c.baseB+v*T) (by omega) hray

theorem semilinear_no_mixed_ray {I : Predicate} {cs : List LinearComponent}
    (hI : SafeInvariant I) (hr : RepresentedBy I cs)
    (hm : ∀ c, c ∈ cs → NoVerticalMix c.periods)
    {a b u v : Nat} (hray : Ray I a b u v) (hu : 0 < u) (hv : 0 < v) :
    False := by
  obtain ⟨A, C, D, hb⟩ := semilinear_cone_bound hr hm
  obtain ⟨a', b', hi, ha, hbb⟩ := mixed_ray_exceeds_bound hI hray hu hv A C D
  rcases hb a' b' hi with h | h <;> omega

theorem component_cross_bound {I : Predicate} {cs : List LinearComponent}
    (hr : RepresentedBy I cs) {c : LinearComponent} (hc : c ∈ cs)
    (hm : ∀ a b u v, Ray I a b u v → 0 < u → 0 < v → False) :
    ∀ a b, c.Contains a b → a ≤ c.baseA ∨ b ≤ c.baseB := by
  classical
  by_cases hp : ∃ u v, (u,v) ∈ c.periods ∧ 0 < u
  · obtain ⟨u, v, huv, hu⟩ := hp
    have hy : ∀ x y, (x,y) ∈ c.periods → y = 0 := by
      intro x y hxy
      by_cases hy : y = 0
      · exact hy
      · have hp := (PeriodSum.single huv).combine (PeriodSum.single hxy)
        have hh := component_ray hr hc PeriodSum.zero hp
        have hh' : Ray I c.baseA c.baseB (u+x) (v+y) := by simpa using hh
        exact False.elim (hm c.baseA c.baseB (u+x) (v+y) hh' (by omega) (by omega))
    intro a b hab
    obtain ⟨x, y, hs, rfl, rfl⟩ := hab
    have hh := hs.second_zero hy
    right
    omega
  · intro a b hab
    obtain ⟨x, y, hs, rfl, rfl⟩ := hab
    have hh : x = 0 := hs.first_zero (by
      intro u v huv
      by_cases hu : u = 0
      · exact hu
      · exact False.elim (hp ⟨u, v, huv, by omega⟩))
    left
    omega

theorem semilinear_cross_bound {I : Predicate} {cs : List LinearComponent}
    (hr : RepresentedBy I cs)
    (hm : ∀ a b u v, Ray I a b u v → 0 < u → 0 < v → False) :
    ∃ A B, ∀ a b, I a b → a ≤ A ∨ b ≤ B := by
  obtain ⟨A, hA⟩ := finite_bound cs LinearComponent.baseA
  obtain ⟨B, hB⟩ := finite_bound cs LinearComponent.baseB
  refine ⟨A, B, ?_⟩
  intro a b hi
  obtain ⟨c, hc, hab⟩ := (hr a b).1 hi
  have hAc := hA c hc
  have hBc := hB c hc
  rcases component_cross_bound hr hc hm a b hab with h | h <;> omega

theorem semilinear_no_horizontal_ray {I : Predicate} {cs : List LinearComponent}
    (hI : SafeInvariant I) (hr : RepresentedBy I cs)
    (hm : ∀ a b u v, Ray I a b u v → 0 < u → 0 < v → False)
    {a b u : Nat} (hray : Ray I a b u 0) (hu : 0 < u) : False := by
  obtain ⟨A, B, hb⟩ := semilinear_cross_bound hr hm
  obtain ⟨a', b', hB, ht⟩ := horizontal_unbounded_height hI hray hu B
  have hi : I (a'+u*(A+1)) b' := by simpa using ht (A+1)
  have hh := Nat.le_mul_of_pos_left (A+1) hu
  rcases hb (a'+u*(A+1)) b' hi with h | h <;> omega

theorem semilinear_periods_zero {I : Predicate} {cs : List LinearComponent}
    (hr : RepresentedBy I cs)
    (hm : ∀ a b u v, Ray I a b u v → 0 < u → 0 < v → False)
    (hh : ∀ a b u, Ray I a b u 0 → 0 < u → False)
    (hv : ∀ a b v, Ray I a b 0 v → 0 < v → False) :
    ∀ c, c ∈ cs → ∀ u v, (u,v) ∈ c.periods → u = 0 ∧ v = 0 := by
  intro c hc u v hp
  have ht := component_period_ray hr hc hp
  by_cases hu : u = 0
  · subst u
    by_cases hv' : v = 0
    · exact ⟨rfl, hv'⟩
    · exact False.elim (hv c.baseA c.baseB v ht (by omega))
  · by_cases hv' : v = 0
    · subst v
      exact False.elim (hh c.baseA c.baseB u ht (by omega))
    · exact False.elim (hm c.baseA c.baseB u v ht (by omega) (by omega))

theorem semilinear_bounded_of_zero_periods {I : Predicate} {cs : List LinearComponent}
    (hr : RepresentedBy I cs)
    (hz : ∀ c, c ∈ cs → ∀ u v, (u,v) ∈ c.periods → u = 0 ∧ v = 0) :
    ∃ N, ∀ a b, I a b → potential a b ≤ N := by
  obtain ⟨N, hN⟩ := finite_bound cs (fun c => potential c.baseA c.baseB)
  refine ⟨N, ?_⟩
  intro a b hi
  obtain ⟨c, hc, x, y, hs, rfl, rfl⟩ := (hr a b).1 hi
  have hx := hs.first_zero (fun u v hp => (hz c hc u v hp).1)
  have hy := hs.second_zero (fun u v hp => (hz c hc u v hp).2)
  simpa [hx, hy] using hN c hc

/-- The finite geometric argument, separated from the arithmetic ray-control
lemmas. The public obstruction below supplies both control hypotheses. -/
theorem semilinear_safe_empty_of_ray_control {I : Predicate}
    (hI : SafeInvariant I) (hs : Semilinear I)
    (hthreshold : ∀ p, 0 < p → ∃ T, ∀ a b, T ≤ a → ¬ Ray I a b 0 p)
    (hconvert : ∀ a b p, 0 < p → Ray I a b 0 p →
      ∃ a' b' u, 0 < u ∧ Ray I a' b' u 0) : ∀ a b, ¬ I a b := by
  obtain ⟨cs, hr⟩ := hs
  have hvm := components_no_vertical_mix hr hthreshold
  have hm : ∀ a b u v, Ray I a b u v → 0 < u → 0 < v → False := by
    intro a b u v ht hu hv
    exact semilinear_no_mixed_ray hI hr hvm ht hu hv
  have hh : ∀ a b u, Ray I a b u 0 → 0 < u → False := by
    intro a b u ht hu
    exact semilinear_no_horizontal_ray hI hr hm ht hu
  have hv : ∀ a b v, Ray I a b 0 v → 0 < v → False := by
    intro a b v ht hv
    obtain ⟨a', b', u, hu, ht'⟩ := hconvert a b v hv ht
    exact hh a' b' u ht' hu
  have hz := semilinear_periods_zero hr hm hh hv
  obtain ⟨N, hN⟩ := semilinear_bounded_of_zero_periods hr hz
  intro a b hi
  obtain ⟨a', b', hi', hp⟩ := safe_potential_unbounded hI ⟨a, b, hi⟩ N
  have := hN a' b' hi'
  omega

/-- No nonempty finite union of linear components can be an inductive safety
invariant for the exact Lucy's Moonlight arithmetic recurrence. -/
theorem semilinear_safe_empty {I : Predicate}
    (hI : SafeInvariant I) (hs : Semilinear I) : ∀ a b, ¬ I a b :=
  semilinear_safe_empty_of_ray_control hI hs
    (vertical_ray_threshold hI) (vertical_ray_yields_horizontal hI)

theorem not_semilinear_safe_nonempty {I : Predicate}
    (hI : SafeInvariant I) (hne : ∃ a b, I a b) : ¬ Semilinear I := by
  intro hs
  obtain ⟨a, b, hi⟩ := hne
  exact semilinear_safe_empty hI hs a b hi

/-- In particular, a semilinear invariant cannot prove safety of the blank
arithmetic start. This is an obstruction to that certificate class. -/
theorem no_semilinear_blank_invariant :
    ¬ ∃ I : Predicate, Semilinear I ∧ SafeInvariant I ∧ I 0 0 := by
  rintro ⟨I, hs, hI, hi⟩
  exact semilinear_safe_empty hI hs 0 0 hi

end Autoproofs.LucysMoonlight.Safety
