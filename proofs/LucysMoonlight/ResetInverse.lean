import proofs.LucysMoonlight.ZeroPhase

/-!
# Canonical parents of completed reset phases

Interlacing excludes two universal-main-orbit points from one normalized
zero orbit. This supplies uniqueness for the explicit first-reset phase
certificates below. It is not a uniqueness statement for arbitrary reachability
through several resets, and injectivity is not a termination argument.
-/

namespace Autoproofs.LucysMoonlight

/-- Recover the main half-counter whose even second counter produces seed y. -/
def zeroSeedParent (y : Nat) : Nat := (3 * y - 1) / 2

/-- Reconstruction after the first zero step, including the nonzero residue
that makes that step a zero update rather than a direct reset. -/
theorem zero_seed_reconstruction (y : Nat) (hy : 1 ≤ y) :
    zeroSeedParent y % 3 ≠ 0 ∧
    (2 * zeroSeedParent y) / 3 + 1 = y ∧
    zeroStep (2 * zeroSeedParent y) = 8 * y - 3 := by
  unfold zeroSeedParent zeroStep
  omega

theorem zero_seed_parent_gap (y : Nat) (hy : 1 ≤ y) :
    zeroSeedParent (normalizedZeroStep y) + 5 ≤ halfStep (zeroSeedParent y) ∧
    halfStep (zeroSeedParent y) ≤ zeroSeedParent (normalizedZeroStep y) + 9 := by
  unfold zeroSeedParent normalizedZeroStep halfStep
  repeat (first | split | omega)

theorem halfStep_almost_monotone (u v : Nat) (h : u ≤ v) :
    halfStep u ≤ halfStep v + 1 := by
  unfold halfStep
  repeat (first | split | omega)

theorem zero_seed_parent_growth (y : Nat) (hy : 3 ≤ y) :
    zeroSeedParent y + 6 ≤ zeroSeedParent (normalizedZeroStep y) := by
  unfold zeroSeedParent normalizedZeroStep
  omega

def zeroRun : Nat → Nat → Nat
  | 0, y => y
  | k+1, y => normalizedZeroStep (zeroRun k y)

theorem zeroRun_ge (k y : Nat) : y ≤ zeroRun k y := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [zeroRun]
    unfold normalizedZeroStep
    omega

/-- Every later point of the transformed zero orbit lies strictly between
consecutive points of the main orbit from the same recovered parent.
Thus two points in one zero orbit cannot both be points of the universal main
orbit (apart from the original point). -/
theorem zero_orbit_interlacing (k y : Nat) (hy : 3 ≤ y) :
    halfRun k (zeroSeedParent y) + 6 ≤ zeroSeedParent (zeroRun (k+1) y) ∧
    zeroSeedParent (zeroRun (k+1) y) + 4 ≤ halfRun (k+1) (zeroSeedParent y) := by
  induction k with
  | zero =>
    have hg := zero_seed_parent_growth y hy
    have hd := zero_seed_parent_gap y (by omega)
    simp only [halfRun, zeroRun]
    omega
  | succ k ih =>
    have hyp := zeroRun_ge (k+1) y
    have hd := zero_seed_parent_gap (zeroRun (k+1) y) (by omega)
    have hu := halfStep_almost_monotone (zeroSeedParent (zeroRun (k+1) y))
      (halfRun (k+1) (zeroSeedParent y)) (by omega)
    have hl := halfStep_almost_monotone (halfRun k (zeroSeedParent y) + 6)
      (zeroSeedParent (zeroRun (k+1) y)) (by omega)
    have he := halfStep_shift (halfRun k (zeroSeedParent y)) 2
    have hh : 3 * 2 = 6 := rfl
    simp only [hh] at he
    rw [he] at hl
    simp only [zeroRun, halfRun] at ih ⊢
    change halfStep (halfRun k (zeroSeedParent y)) + 6 ≤
        zeroSeedParent (normalizedZeroStep (zeroRun (k+1) y)) ∧
      zeroSeedParent (normalizedZeroStep (zeroRun (k+1) y)) + 4 ≤
        halfStep (halfRun (k+1) (zeroSeedParent y))
    constructor <;> omega

theorem halfStep_gt (n : Nat) : n < halfStep n := by
  unfold halfStep
  repeat (first | split | omega)

theorem halfRun_add (m n x : Nat) :
    halfRun (m+n) x = halfRun m (halfRun n x) := by
  induction m with
  | zero => simp only [Nat.zero_add, halfRun]
  | succ m ih => simp only [Nat.succ_add, halfRun, ih]

theorem halfRun_time_mono (i j x : Nat) (h : i ≤ j) :
    halfRun i x ≤ halfRun j x := by
  induction j generalizing i with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases hij : i ≤ j
    · have hprev := ih i hij
      have hg := halfStep_gt (halfRun j x)
      simp only [halfRun]
      omega
    · have hi : i = j+1 := by omega
      subst i
      exact Nat.le_refl _

/-- A transformed zero orbit from a point of the universal main orbit never
returns to that orbit at a positive later zero time. -/
theorem zero_orbit_no_return (j k ell y : Nat) (hy : 3 ≤ y)
    (hstart : halfRun j 4 = zeroSeedParent y) :
    zeroSeedParent (zeroRun (k+1) y) ≠ halfRun ell 4 := by
  have hb := zero_orbit_interlacing k y hy
  have he0 : halfRun k (zeroSeedParent y) = halfRun (k+j) 4 := by
    rw [halfRun_add, hstart]
  have he1 : halfRun (k+1) (zeroSeedParent y) = halfRun (k+j+1) 4 := by
    calc
      halfRun (k+1) (zeroSeedParent y) = halfRun (k+1) (halfRun j 4) := by rw [hstart]
      _ = halfRun ((k+1)+j) 4 := (halfRun_add (k+1) j 4).symm
      _ = halfRun (k+j+1) 4 := by congr 1; omega
  rw [he0, he1] at hb
  intro he
  by_cases hh : ell ≤ k+j
  · have hm := halfRun_time_mono ell (k+j) 4 hh
    omega
  · have hm := halfRun_time_mono (k+j+1) ell 4 (by omega)
    omega

theorem halfRun_time_injective (i j x : Nat)
    (h : halfRun i x = halfRun j x) : i = j := by
  by_cases hij : i < j
  · have hm := halfRun_time_mono (i+1) j x (by omega)
    have hg := halfStep_gt (halfRun i x)
    simp only [halfRun] at hm
    omega
  · by_cases hji : j < i
    · have hm := halfRun_time_mono (j+1) i x (by omega)
      have hg := halfStep_gt (halfRun j x)
      simp only [halfRun] at hm
      omega
    · omega

theorem zeroRun_add (m n y : Nat) :
    zeroRun (m+n) y = zeroRun m (zeroRun n y) := by
  induction m with
  | zero => simp only [Nat.zero_add, zeroRun]
  | succ m ih => simp only [Nat.succ_add, zeroRun, ih]

theorem zeroRun_injective (k y z : Nat) (h : zeroRun k y = zeroRun k z) : y = z := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply ih
    simp only [zeroRun, normalizedZeroStep] at h
    omega

private theorem zero_origin_unique_le (j k t u y z : Nat)
    (_hy : 3 ≤ y) (hz : 3 ≤ z)
    (hj : halfRun j 4 = zeroSeedParent y) (hk : halfRun k 4 = zeroSeedParent z)
    (htu : t ≤ u) (he : zeroRun t y = zeroRun u z) : j = k := by
  rw [show u = t + (u-t) by omega, zeroRun_add] at he
  have hyz := zeroRun_injective t y (zeroRun (u-t) z) he
  by_cases htu_eq : t = u
  · subst u
    simp only [Nat.sub_self, zeroRun] at hyz
    apply halfRun_time_injective j k 4
    rw [hj, hk, hyz]
  · have hd : u-t = (u-t-1)+1 := by omega
    have hno := zero_orbit_no_return k (u-t-1) j z hz hk
    rw [hd] at hyz
    rw [← hyz, ← hj] at hno
    exact False.elim (hno rfl)

/-- If two zero excursions start at universal main points and have a common
endpoint, their universal starting indices coincide. Domain `y,z ≥ 3` follows
from the universal minimum half counter four. -/
theorem zero_origin_unique (j k t u y z : Nat)
    (hy : 3 ≤ y) (hz : 3 ≤ z)
    (hj : halfRun j 4 = zeroSeedParent y) (hk : halfRun k 4 = zeroSeedParent z)
    (he : zeroRun t y = zeroRun u z) : j = k := by
  by_cases htu : t ≤ u
  · exact zero_origin_unique_le j k t u y z hy hz hj hk htu he
  · exact (zero_origin_unique_le k j u t z y hz hy hk hj (by omega) he.symm).symm

/-- Cumulative main-phase counter cost from the universal start. -/
def phaseWeight : Nat → Nat
  | 0 => 0
  | j+1 => phaseWeight j + mainCost (2 * halfRun j 4)

theorem run_one (s : State) : run 1 s = step s := by
  cases hs : step s with
  | none => simp only [run, hs]
  | some p => cases p; simp only [run, hs]

/-- A main step is valid whenever its exact cost fits the remaining counter,
including cost one from first counter one. -/
theorem main_step_with_budget (a b : Nat) (h : mainCost b ≤ a) :
    step (some (a, b)) = some (a - mainCost b, mainStep b) := by
  have ha0 : a ≠ 0 := by
    unfold mainCost at h
    split at h <;> omega
  by_cases hr : b % 3 = 0
  · simp [step, mainCost, mainStep, ha0, hr]
  · have ha1 : a ≠ 1 := by simp only [mainCost, if_neg hr] at h; omega
    by_cases hr1 : b % 3 = 1 <;> simp [step, mainCost, mainStep, ha0, ha1, hr, hr1]

/-- The universal main trajectory supplies the actual macro prefix while
its cumulative cost fits. -/
theorem main_prefix (j a : Nat) (h : phaseWeight j ≤ a) :
    run j (some (a, 8)) = some (a - phaseWeight j, 2 * halfRun j 4) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hw : phaseWeight j ≤ a := by simp only [phaseWeight] at h; omega
    have hs := main_step_with_budget (a - phaseWeight j) (2 * halfRun j 4)
      (by simp only [phaseWeight] at h; omega)
    rw [main_even] at hs
    rw [run_add, ih hw, run_one, hs]
    simp only [phaseWeight, halfRun]
    congr 2
    omega

/-- A guarded normalized zero excursion is an actual macro prefix. -/
theorem zero_prefix (t y : Nat) (hy : 1 ≤ y)
    (hguard : ∀ i, i < t → zeroRun i y % 3 ≠ 0) :
    run t (some (0, 8 * y - 3)) = some (0, 8 * zeroRun t y - 3) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hyp : 1 ≤ zeroRun t y := by have hg := zeroRun_ge t y; omega
    have hng := hguard t (by omega)
    have hmod : (8 * zeroRun t y - 3) % 3 ≠ 0 := by
      have he := normalized_zero_exit (zeroRun t y) hyp
      omega
    have hs : step (some (0, 8 * zeroRun t y - 3)) =
        some (0, 8 * normalizedZeroStep (zeroRun t y) - 3) := by
      simp only [step]
      rw [if_pos True.intro, if_neg hmod]
      exact congrArg (fun b : Nat => (some (0, b) : State))
        (normalized_zero_step (zeroRun t y) hyp)
    rw [run_add, ih (fun i hi => hguard i (by omega)), run_one, hs]
    rfl

theorem halfStep_growth_cost (n : Nat) (hn : 4 ≤ n) :
    n + 2 * mainCost (2*n) ≤ halfStep n := by
  rw [half_cost]
  unfold halfStep
  repeat (first | split | omega)

/-- The universal counter grows faster than twice its accumulated cost. -/
theorem halfRun_weight_lower (j : Nat) :
    2 * phaseWeight j + 4 ≤ halfRun j 4 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hg := halfStep_growth_cost (halfRun j 4) (by omega)
    simp only [phaseWeight, halfRun]
    omega

/-- Normal forms for one completed reset phase. The zero constructor includes
the first-exit guard. These certificates describe a single phase, not an
arbitrary chain of checkpoint-to-checkpoint reachability. -/
inductive ResetCertificate (a A : Nat) : Prop
  | immediate (j : Nat) (hj : 0 < j) (hmod : A % 4 = 0)
      (horbit : halfRun j 4 = 2 * A + 3) (hweight : phaseWeight j = a + 1)
  | zero (j t y : Nat) (hy : 3 ≤ y)
      (horbit : halfRun j 4 = zeroSeedParent y) (hweight : phaseWeight j = a)
      (hprefix : ∀ i, i < t → zeroRun i y % 3 ≠ 0)
      (hexit : zeroRun t y % 3 = 0)
      (houtput : A + 2 = 16 * (zeroRun t y / 3))

/-- Canonical ancestry contracts: every certified parent is smaller than
its output. This proves termination of reverse ancestry checks, not termination
of forward execution. -/
theorem reset_certificate_parent_lt (a A : Nat) (h : ResetCertificate a A) : a < A := by
  cases h with
  | immediate j _ _ horbit hweight =>
    have hg := halfRun_weight_lower j
    omega
  | zero j t y hy horbit hweight _ hexit houtput =>
    have hg := halfRun_weight_lower j
    have hyT := zeroRun_ge t y
    unfold zeroSeedParent at horbit
    omega

/-- A fixed output has at most one parent among the explicit single-phase
certificates. This does not assert eventual halting or eventual resetting. -/
theorem reset_certificate_parent_unique (a b A : Nat)
    (ha : ResetCertificate a A) (hb : ResetCertificate b A) : a = b := by
  cases ha with
  | immediate j hj hmod horbit hweight =>
    cases hb with
    | immediate k hk _ horbit' hweight' =>
      have he : j = k := halfRun_time_injective j k 4 (horbit.trans horbit'.symm)
      subst k
      omega
    | zero k t y hy _ _ _ _ hout => omega
  | zero j t y hy horbit hweight _ hexit hout =>
    cases hb with
    | immediate k hk hmod _ _ => omega
    | zero k u z hz horbit' hweight' _ hexit' hout' =>
      have he : zeroRun t y = zeroRun u z := by omega
      have hjk := zero_origin_unique j k t u y z hy hz horbit horbit' he
      subst k
      omega

/-- Every certificate yields the stated actual checkpoint after a positive
number of macro steps. Its constructor guards describe a single reset phase;
this theorem alone does not classify every possible return trace. -/
theorem reset_certificate_sound (a A : Nat) (h : ResetCertificate a A) :
    ∃ t, 0 < t ∧ run t (some (a, 8)) = some (A, 8) := by
  cases h with
  | immediate j hj hmod horbit hweight =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [halfRun, phaseWeight] at horbit hweight
      have hc : (halfRun j 4 % 3 = 0 ∧ a = phaseWeight j) ∨
          (halfRun j 4 % 3 = 1 ∧ a = phaseWeight j + 1) := by
        rw [half_cost] at hweight
        by_cases hr0 : halfRun j 4 % 3 = 0
        · simp only [if_pos hr0] at hweight
          exact Or.inl ⟨hr0, by omega⟩
        · by_cases hr1 : halfRun j 4 % 3 = 1
          · simp only [if_neg hr0] at hweight
            exact Or.inr ⟨hr1, by omega⟩
          · simp only [halfStep, if_neg hr0, if_neg hr1] at horbit
            omega
      have hw : phaseWeight j ≤ a := by omega
      have hb : (a - phaseWeight j = 0 ∧ halfRun j 4 % 3 = 0) ∨
          (a - phaseWeight j = 1 ∧ halfRun j 4 % 3 = 1) := by omega
      obtain ⟨A', hs, he⟩ := direct_reset (a - phaseWeight j) (halfRun j 4) hb
      have heA : A' = A := by omega
      subst A'
      refine ⟨j+1, by omega, ?_⟩
      rw [run_add, main_prefix j a hw, run_one, hs]
  | zero j t y hy horbit hweight hguard hexit houtput =>
    have hmain : run j (some (a, 8)) = some (0, 2 * zeroSeedParent y) := by
      simpa only [hweight, horbit, Nat.sub_self] using main_prefix j a (by omega)
    have hrec := zero_seed_reconstruction y (by omega)
    have hnz : (2 * zeroSeedParent y) % 3 ≠ 0 := by omega
    have hfirst : step (some (0, 2 * zeroSeedParent y)) = some (0, 8*y-3) := by
      simp only [step]
      rw [if_pos True.intro, if_neg hnz]
      exact congrArg (fun b : Nat => (some (0, b) : State)) hrec.2.2
    have hzero := zero_prefix t y (by omega) hguard
    have hyp : 3 ≤ zeroRun t y := by have hg := zeroRun_ge t y; omega
    have hmod : (8 * zeroRun t y - 3) % 3 = 0 :=
      (normalized_zero_exit (zeroRun t y) (by omega)).2 hexit
    have hlast : step (some (0, 8 * zeroRun t y - 3)) = some (A, 8) := by
      simp only [step]
      rw [if_pos True.intro, if_pos hmod]
      have he : 2 * ((8 * zeroRun t y - 3) / 3) = A := by omega
      rw [he]
    refine ⟨j+1+t+1, by omega, ?_⟩
    rw [run_add, run_add, run_add, hmain]
    simp only [run_one, hfirst, hzero, hlast]

theorem half_step_growth_three (n : Nat) : 2*n+3 ≤ halfStep n := by
  unfold halfStep
  repeat (first | split | omega)

theorem half_run_power_lower (j : Nat) : 4*2^j ≤ halfRun j 4 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hg := half_step_growth_three (halfRun j 4)
    simp only [halfRun, Nat.pow_succ]
    omega

theorem phase_weight_upper (j : Nat) : phaseWeight j ≤ 2*j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hc : mainCost (2*halfRun j 4) ≤ 2 := by
      unfold mainCost
      split <;> omega
    simp only [phaseWeight]
    omega

/-- An exponential lower bound on each certified reset's output.
This constrains backwards ancestry, not the existence of a next reset. -/
theorem reset_certificate_exponential_growth (a A : Nat)
    (h : ResetCertificate a A) : 4*2^(a/2) ≤ A := by
  cases h with
  | immediate j hj _ horbit hweight =>
    cases j with
    | zero => omega
    | succ j =>
      have hw := phase_weight_upper (j+1)
      have he : a/2 ≤ j := by omega
      have hp := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0 < 2) he)
      have hg := half_run_power_lower j
      have hstep := half_step_growth_three (halfRun j 4)
      simp only [halfRun] at horbit
      omega
  | zero j t y hy horbit hweight _ hexit houtput =>
    have hw := phase_weight_upper j
    have he : a/2 ≤ j := by omega
    have hp := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0 < 2) he)
    have hg := half_run_power_lower j
    have hz := zeroRun_ge t y
    unfold zeroSeedParent at horbit
    omega

end Autoproofs.LucysMoonlight
