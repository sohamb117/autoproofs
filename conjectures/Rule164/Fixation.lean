import conjectures.Rule164.Dynamics
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic

namespace Autoproofs.Rule164

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Index disjoint adjacent pairs by the integers. All sites occur exactly once. -/
abbrev Pairs := ℤ → Bool × Bool

def unpack (ω : Pairs) (j : ℤ) : Bool :=
  if (-j)%2=0 then (ω ((-j)/2)).1 else (ω ((-j)/2)).2

private theorem wall_of_pair (ω : Pairs) (i : ℤ) (h : ω i=(false,false)) :
    Wall (unpack ω) (-2*i) := by
  constructor <;> simp [unpack,show -(-2*i-1)=i*2+1 by ring,show -(-2*i)=i*2 by ring,h]; rw [show (1+2*i)/2=i by omega,h]

noncomputable abbrev iid (μ : Measure Bool) [IsProbabilityMeasure μ] : Measure Pairs :=
  Measure.infinitePi (fun _ : ℤ => μ.prod μ)

private def noPair : Set (Bool × Bool) := {(false,false)}ᶜ
private def indices (k : ℕ) : Finset ℤ := (Finset.range k).map Nat.castEmbedding
private def bad (k : ℕ) : Set Pairs := Set.pi (indices k) (fun _ => noPair)

private theorem pair_mass (μ : Measure Bool) [IsProbabilityMeasure μ] :
    (μ.prod μ).real noPair=1-(μ.real {false})^2 := by
  have eq : ({(false,false)} : Set (Bool × Bool)) = ({false} : Set Bool) ×ˢ {false} := by
    ext ⟨a,b⟩; cases a <;> cases b <;> decide
  rw [noPair,measureReal_compl (measurableSet_singleton _),measureReal_univ_eq_one,
    eq,Measure.real,Measure.prod_prod,ENNReal.toReal_mul,pow_two]
  rfl

private theorem bad_mass (μ : Measure Bool) [IsProbabilityMeasure μ] (k : ℕ) :
    (iid μ).real (bad k)=(1-(μ.real {false})^2)^k := by
  have hm : MeasurableSet noPair := (measurableSet_singleton _).compl
  rw [Measure.real,bad,iid,Measure.infinitePi_pi _ (fun _ _ => hm)]
  simpa only [Finset.prod_const,indices,Finset.card_map,Finset.card_range,ENNReal.toReal_pow] using
    congrArg (fun r : ℝ => r^k) (pair_mass μ)

private theorem freeze_outside_bad {k : ℕ} {ω : Pairs} (h : ω ∉ bad k) :
    ∀ t u : ℕ, 4*k≤t → 4*k≤u → run (unpack ω) t 0=run (unpack ω) u 0 := by
  classical
  change ¬ ∀ j ∈ indices k, ω j ∈ noPair at h
  push_neg at h
  obtain ⟨j,hj,hp⟩ := h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
  have iw : i<k := Finset.mem_range.mp hi
  have hw : ω (i:ℤ)=(false,false) := by simpa [noPair] using hp
  intro t u ht hu
  have hs := fixed_from_wall (2*i) (unpack ω) (-2*(i:ℤ)) (wall_of_pair ω i hw) t u (by omega) (by omega)
  simpa [Nat.cast_mul] using hs

def onAt (t : ℕ) : Set Pairs := {ω | run (unpack ω) t 0=true}

def eventuallyOn : Set Pairs := {ω | ∃ T : ℕ, ∀ u, T≤u → run (unpack ω) u 0=true}

private theorem measurable_site (t : ℕ) (j : ℤ) :
    Measurable (fun ω : Pairs => run (unpack ω) t j) := by
  induction t generalizing j with
  | zero =>
    change Measurable (fun ω : Pairs => unpack ω j)
    unfold unpack
    split <;> first | exact measurable_fst.comp (measurable_pi_apply _) |
      exact measurable_snd.comp (measurable_pi_apply _)
  | succ t ih =>
    let g : Bool × (Bool × Bool) → Bool := fun x => gate x.1 x.2.1 x.2.2
    have hg : Measurable g := Measurable.of_discrete
    exact hg.comp ((ih (j-1)).prodMk ((ih j).prodMk (ih (j+1))))

theorem measurable_onAt (t : ℕ) : MeasurableSet (onAt t) :=
  (measurable_site t 0) (measurableSet_singleton true)

theorem measurable_eventuallyOn : MeasurableSet eventuallyOn := by
  have h : eventuallyOn = ⋃ T : ℕ, ⋂ u : ℕ, ⋂ (_ : T≤u), onAt u := by
    ext ω; simp [eventuallyOn,onAt]
  rw [h]
  exact MeasurableSet.iUnion (fun _ => MeasurableSet.iInter (fun _ =>
    MeasurableSet.iInter (fun _ => measurable_onAt _)))

/-- Probability that the cell ever differs from its time-4k state thereafter. -/
theorem later_change_probability (μ : Measure Bool) [IsProbabilityMeasure μ] (k : ℕ) :
    (iid μ).real {ω | ∃ t≥4*k, run (unpack ω) t 0≠run (unpack ω) (4*k) 0}
      ≤ (1-(μ.real {false})^2)^k := by
  rw [← bad_mass]
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  rintro ω ⟨t,ht,hh⟩
  by_contra h
  exact hh (freeze_outside_bad h t _ ht le_rfl)

/-- Uniform geometric error bound on the actual site density, under iid Bernoulli input. -/
theorem density_error (μ : Measure Bool) [IsProbabilityMeasure μ] (k t : ℕ) (ht : 4*k≤t) :
    |(iid μ).real (onAt t) - (iid μ).real eventuallyOn| ≤ (1-(μ.real {false})^2)^k := by
  have eqv {ω : Pairs} (h : ω ∉ bad k) : ω ∈ onAt t ↔ ω ∈ eventuallyOn := by
    constructor
    · intro on
      exact ⟨t,fun u hu => (freeze_outside_bad h u t (by omega) ht).trans on⟩
    · rintro ⟨T,hT⟩
      exact (freeze_outside_bad h t (max T t) ht (by omega)).trans (hT _ (le_max_left _ _))
  have sub {s v : Set Pairs} (H : ∀ ω ∈ s, ω ∉ bad k → ω ∈ v) :
      (iid μ).real s ≤ (iid μ).real v + (iid μ).real (bad k) := by
    apply le_trans (b := (iid μ).real (v ∪ bad k)) _ (measureReal_union_le _ _)
    apply measureReal_mono (h₂ := measure_ne_top _ _)
    intro ω hs
    by_cases hb : ω ∈ bad k
    · exact Or.inr hb
    · exact Or.inl (H ω hs hb)
  have h₁ := sub (s := onAt t) (v := eventuallyOn) (fun _ ho hb => (eqv hb).mp ho)
  have h₂ := sub (s := eventuallyOn) (v := onAt t) (fun _ ho hb => (eqv hb).mpr ho)
  rw [← bad_mass]
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

/-- Convergence to the density of sites which have permanently turned on. -/
theorem density_tendsto (μ : Measure Bool) [IsProbabilityMeasure μ]
    (h : 0<μ.real {false}) :
    Tendsto (fun t => (iid μ).real (onAt t)) atTop (𝓝 ((iid μ).real eventuallyOn)) := by
  have hu : μ.real {false} ≤ 1 := by
    simpa only [measureReal_univ_eq_one] using (measureReal_mono (μ := μ) (Set.subset_univ ({false} : Set Bool)))
  have hn : 0 ≤ 1-(μ.real {false})^2 := by nlinarith [mul_nonneg h.le (sub_nonneg.mpr hu)]
  have hl : 1-(μ.real {false})^2<1 := by nlinarith [sq_pos_of_pos h]
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨k,hk⟩ := Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hn hl) ε he
  use 4*k
  intro t ht
  rw [Real.dist_eq]
  exact (density_error μ k t ht).trans_lt (by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (pow_nonneg hn k)] using hk k le_rfl)

end Autoproofs.Rule164
