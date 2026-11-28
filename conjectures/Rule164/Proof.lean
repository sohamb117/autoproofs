import conjectures.Rule164.Recurrence
import conjectures.Rule164.Fixation
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

noncomputable section
namespace Autoproofs.Rule164
open MeasureTheory Finset Polynomial
open scoped ENNReal Polynomial

private abbrev siteLaw (μ : Measure Bool) [IsProbabilityMeasure μ] : Measure Config :=
  Measure.infinitePi (fun _ : ℤ => μ)

private def pattern (D S : Finset ℤ) : Set Config :=
  Set.pi D (fun j => {configuration S j})

private theorem measurable_pattern (D S : Finset ℤ) : MeasurableSet (pattern D S) :=
  MeasurableSet.pi D.countable_toSet (fun _ _ => measurableSet_singleton _)

private theorem pattern_mass (μ : Measure Bool) [IsProbabilityMeasure μ] (D S : Finset ℤ)
    (h : S ⊆ D) :
    (siteLaw μ).real (pattern D S)=(μ.real {false})^S.card*(1-μ.real {false})^(D.card-S.card) := by
  have htrue : μ.real {true}=1-μ.real {false} := by
    have eq : ({true} : Set Bool)={false}ᶜ := by ext b; cases b <;> decide
    rw [eq,measureReal_compl (measurableSet_singleton _),measureReal_univ_eq_one]
  rw [Measure.real,pattern,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod]
  rw [← sdiff_union_of_subset h,prod_union sdiff_disjoint]
  · have a : (∏ j ∈ D \ S, (μ {configuration S j}).toReal) = (μ.real {true})^(D \ S).card := by
      rw [← prod_const]
      apply prod_congr rfl
      intro i hi
      simp [configuration,(mem_sdiff.mp hi).2,Measure.real]
    have b : (∏ j ∈ S, (μ {configuration S j}).toReal)=(μ.real {false})^S.card := by
      rw [← prod_const]
      apply prod_congr rfl
      intro i hi
      simp [configuration,hi,Measure.real]
    rw [a,b,htrue,card_sdiff h,sdiff_union_of_subset h,mul_comm]

/-- The polynomial in the recurrence theorem evaluates to the actual probability on ℤ. -/
theorem densityPolynomial_eq_probability (μ : Measure Bool) [IsProbabilityMeasure μ] (t : ℕ) :
    (densityPolynomial t).eval (μ.real {false}) = (siteLaw μ).real {x | run x t 0=true} := by
  classical
  let D := coneSites t
  let W := D.powerset.filter (fun S => run (configuration S) t 0=false)
  let off : Set Config := {x | run x t 0=false}
  have fitted (S : Finset ℤ) (x : Config) (hp : x ∈ pattern D S) :
      run x t 0=run (configuration S) t 0 := by
    apply cone
    intro i hl hr
    exact hp i (mem_Icc.mpr ⟨by simpa using hl,by simpa using hr⟩)
  have allOff : off = ⋃ S ∈ W, pattern D S := by
    ext x
    simp only [Set.mem_iUnion,exists_prop]
    constructor
    · intro hx
      let S := D.filter (fun i => x i=false)
      have hp : x ∈ pattern D S := by
        intro i hi
        change x i = configuration S i
        change i ∈ D at hi
        cases h : x i <;> simp [configuration,S,hi,h]
      exact ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),(fitted _ _ hp).symm.trans hx⟩,hp⟩
    · rintro ⟨S,hS,hp⟩
      exact (fitted _ _ hp).trans (mem_filter.mp hS).2
  have dis : Set.PairwiseDisjoint (↑W) (pattern D) := by
    intro S hS R hR ne
    apply Set.disjoint_left.mpr
    intro x xs xr
    apply ne
    have hs := mem_powerset.mp (mem_filter.mp hS).1
    have hr := mem_powerset.mp (mem_filter.mp hR).1
    ext j
    by_cases hj : j ∈ D
    · have eq := (xs j hj).symm.trans (xr j hj)
      change configuration S j=configuration R j at eq
      simpa [configuration] using eq
    · exact iff_of_false (fun h => hj (hs h)) (fun h => hj (hr h))
  have mo : MeasurableSet off := by
    rw [allOff]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion (fun _ => measurable_pattern _ _)
  have ons : {x : Config | run x t 0=true}=offᶜ := by ext x; simp [off]
  have dc : D.card=2*t+1 := by simp [D,coneSites,Int.card_Icc]; omega
  let q := μ.real {false}
  have mass : (siteLaw μ).real off =
      ∑ m ∈ range (2*t+2), (offCount t m:ℝ)*q^m*(1-q)^(2*t+1-m) := by
    rw [allOff,measureReal_biUnion_finset dis (fun _ _ => measurable_pattern _ _)]
    calc
      _ = ∑ S ∈ W, q^S.card*(1-q)^(D.card-S.card) := by
        apply sum_congr rfl
        intro S hS
        exact pattern_mass μ D S (mem_powerset.mp (mem_filter.mp hS).1)
      _ = _ := by
        rw [show W=D.powerset.filter (fun S => run (configuration S) t 0=false) by rfl,
          sum_filter,sum_powerset,dc,show 2*t+1+1=2*t+2 by omega]
        apply sum_congr rfl
        intro m _
        rw [← sum_filter]
        calc
          _ = ∑ _S ∈ (D.powersetCard m).filter (fun S => run (configuration S) t 0=false),
                q^m*(1-q)^(2*t+1-m) := by
            apply sum_congr rfl
            intro S hS
            rw [(mem_powersetCard.mp (mem_filter.mp hS).1).2]
          _ = _ := by simp [offCount,D,nsmul_eq_mul,mul_assoc]
  rw [ons,measureReal_compl mo,measureReal_univ_eq_one,mass,densityPolynomial]
  simp only [eval_sub,eval_one,eval_finset_sum,eval_mul,eval_pow,eval_X,eval_C]
  congr 1
  apply sum_congr rfl
  intro m _
  dsimp [q]
  ring

/-- Clearing a common denominator gives the same obstruction over the real rational functions. -/
theorem no_rational_recurrence (d T : ℕ) (A : Fin d → FractionRing ℝ[X])
    (h : ∀ n≥T, ∑ i, A i * algebraMap ℝ[X] (FractionRing ℝ[X]) (densityPolynomial (n+i))=0) :
    ∀ i, A i=0 := by
  let ι := algebraMap ℝ[X] (FractionRing ℝ[X])
  have inject : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℝ[X]) A
  have hb' (i : Fin d) : ∃ a : ℝ[X], ι a=ι b.val*A i := by
    simpa only [Algebra.smul_def] using (hb i : ∃ a : ℝ[X], ι a=b.val • A i)
  choose B hB using hb'
  have zero := no_polynomial_recurrence d T B (fun n hn => by
    apply inject
    rw [map_sum,map_zero]
    simp_rw [map_mul,hB,mul_assoc]
    rw [← Finset.mul_sum,h n hn,mul_zero])
  have hn : ι b.val≠0 := by
    intro e
    have H : b.val=0 := inject ((map_zero ι).symm ▸ e)
    exact (mem_nonZeroDivisors_iff_ne_zero.mp b.property) H
  intro i
  have eq := hB i
  rw [zero,map_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left hn

end Autoproofs.Rule164
