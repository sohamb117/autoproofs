import proofs.LucysMoonlight.WeightedForest

/-!
# A zero reset lies between consecutive compressed main labels

The algebraic zero shadow stays in a moving gap of the compressed main
orbit. If a finite guarded zero excursion exits, its new fuel lies strictly
between the corresponding doubled main labels, beyond any helper at the
lower endpoint. This does not decide the outcome at that new fuel, and does
not assert that an arbitrary zero excursion exits.
-/

namespace Autoproofs.LucysMoonlight.ForestGap
open WeightedForest

theorem zero_mono {u v : Nat} (h : u ≤ v) :
    normalizedZeroStep u ≤ normalizedZeroStep v := by
  unfold normalizedZeroStep
  omega

theorem lower_step_gap (m : Nat) (_hm : 1 ≤ m) :
    next m+4 ≤ normalizedZeroStep (m+3) := by
  unfold next nextOffset normalizedZeroStep
  repeat (first | split | omega)

theorem upper_step_gap (m : Nat) (hm : 1 ≤ m) :
    normalizedZeroStep (m-1)+3 ≤ next m := by
  unfold next nextOffset normalizedZeroStep
  repeat (first | split | omega)

theorem next_growth (m : Nat) (hm : 2 ≤ m) : m+4 ≤ next m := by
  unfold next nextOffset
  repeat (first | split | omega)

theorem iterate_ge (j m : Nat) : m ≤ iterate j m := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have hg := child_gt_parent (iterate j m) (next (iterate j m))
      (selected_child (iterate j m))
    change m ≤ next (iterate j m)
    omega

theorem iterate_add (j t m : Nat) : iterate (j+t) m=iterate t (iterate j m) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change next (iterate (j+t) m)=next (iterate t (iterate j m))
    rw [ih]

/-- The interval propagates algebraically even past a hypothetical exit.
Its interpretation as an actual zero excursion requires the later guards. -/
theorem zero_shadow (t m : Nat) (hm : 2 ≤ m) :
    iterate t m+3 ≤ zeroRun t (next m-1) ∧
      zeroRun t (next m-1)+1 ≤ iterate (t+1) m := by
  induction t with
  | zero =>
    have hg := next_growth m hm
    change m+3 ≤ next m-1 ∧ next m-1+1 ≤ next m
    constructor <;> omega
  | succ t ih =>
    have hg := iterate_ge t m
    have hg' := iterate_ge (t+1) m
    have hl := Nat.le_trans (lower_step_gap (iterate t m) (by omega))
      (zero_mono ih.1)
    have hu0 := zero_mono (show zeroRun t (next m-1) ≤ iterate (t+1) m-1 by omega)
    have hu1 := upper_step_gap (iterate (t+1) m) (by omega)
    change next (iterate t m)+3 ≤ normalizedZeroStep (zeroRun t (next m-1)) ∧
      normalizedZeroStep (zeroRun t (next m-1))+1 ≤ next (iterate (t+1) m)
    constructor <;> omega

/-- At a terminal zero state, half the reset fuel is strictly inside the
next compressed-main gap, with margins three and four respectively. -/
theorem zero_exit_gap (t m : Nat) (hm : 2 ≤ m)
    (hexit : zeroRun t (next m-1)%3=0) :
    iterate (t+1) m+3 ≤ zeroNext (zeroRun t (next m-1)) ∧
      zeroNext (zeroRun t (next m-1))+4 ≤ iterate (t+2) m := by
  obtain ⟨hl,hu⟩ := zero_shadow t m hm
  have hg := iterate_ge t m
  have hg' := iterate_ge (t+1) m
  have hl' := Nat.le_trans (lower_step_gap (iterate t m) (by omega)) (zero_mono hl)
  have hu0 := zero_mono (show zeroRun t (next m-1) ≤ iterate (t+1) m-1 by omega)
  have hu1 := upper_step_gap (iterate (t+1) m) (by omega)
  change next (iterate t m)+3 ≤ zeroNext (zeroRun t (next m-1)) ∧
    zeroNext (zeroRun t (next m-1))+4 ≤ next (iterate (t+1) m)
  unfold normalizedZeroStep at hl' hu0 hu1
  unfold zeroNext
  constructor <;> omega

private theorem universal_positive (j : Nat) (hj : 1 ≤ j) : 4 ≤ iterate j 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  change 4 ≤ iterate (k+1) 1
  rw [show k+1=1+k by omega,iterate_add]
  exact iterate_ge k 4

/-- Actual phase execution and its terminal gap, conditional on every zero
guard and a finite exit. There are `t+1` zero updates: the seed construction,
then t normalized updates; the reset itself is one further macro step. -/
theorem finite_zero_reset_gap (j t : Nat) (hj : 1 ≤ j)
    (hentry : iterate j 1%3≠0)
    (hguard : ∀ i, i<t → zeroRun i (next (iterate j 1)-1)%3≠0)
    (hexit : zeroRun t (next (iterate j 1)-1)%3=0) :
    let A := 2*zeroNext (zeroRun t (next (iterate j 1)-1))
    run (j+1+t+1) (some (phaseWeight j,8))=some (A,8) ∧
      iterate (j+t+1) 1+3 ≤ A/2 ∧ A/2+4 ≤ iterate (j+t+2) 1 := by
  have hm := universal_positive j hj
  have hseed := next_growth (iterate j 1) (by omega)
  have hy : 1 ≤ next (iterate j 1)-1 := by omega
  have hyp : 1 ≤ zeroRun t (next (iterate j 1)-1) := by
    have := zeroRun_ge t (next (iterate j 1)-1)
    omega
  have hmain : run j (some (phaseWeight j,8))=some (0,2*decode (iterate j 1)) := by
    simpa only [Nat.sub_self,universal_decode] using
      main_prefix j (phaseWeight j) (Nat.le_refl _)
  have hfirst := zero_entry_label (iterate j 1) hentry
  have hzero := zero_prefix t (next (iterate j 1)-1) hy hguard
  have hlast := zero_exit_label (zeroRun t (next (iterate j 1)-1)) hyp hexit
  dsimp only
  constructor
  · rw [run_add,run_add,run_add,hmain]
    simp only [run_one,hfirst,hzero,hlast]
  · have hb := zero_exit_gap t (iterate j 1) (by omega) hexit
    have he1 : iterate (j+t+1) 1=iterate (t+1) (iterate j 1) := by
      rw [show j+t+1=j+(t+1) by omega,iterate_add]
    have he2 : iterate (j+t+2) 1=iterate (t+2) (iterate j 1) := by
      rw [show j+t+2=j+(t+2) by omega,iterate_add]
    rw [he1,he2]
    constructor <;> omega

/-- The omitted universal entry j=0 has seed three and exits immediately:
one seed-construction update followed by one reset produces fuel fourteen. -/
theorem initial_zero_reset : run 2 (some (0,8))=some (14,8) := rfl

/-- The exceptional reset is also beyond the lower node and its helper,
and before the next original label. No selected-path counting is used. -/
theorem initial_zero_gap : 2*iterate 1 1+1<14 ∧ 14<2*iterate 2 1 := by
  change 9<14 ∧ 14<28
  constructor <;> omega

#print axioms zero_shadow
#print axioms zero_exit_gap
#print axioms finite_zero_reset_gap
#print axioms initial_zero_reset
#print axioms initial_zero_gap

end Autoproofs.LucysMoonlight.ForestGap
