import proofs.Antihydra.GenerationExtinction
import proofs.Antihydra.GenerationDrift

namespace Antihydra.GenerationMinimum

open GenerationExtinction GenerationDrift
open private even_mono from proofs.Antihydra.GenerationExtinction

noncomputable def observed (k : ℕ) : ℝ := drift (endpoint k) (width k)
noncomputable def minimumValue : ℝ := ⨅ k : ℕ, observed k

private theorem positive_floor (k : ℕ) : 0≤observed k := by
  have lower := (bounds (endpoint k) (width k)).1
  have p : (1:ℝ)≤(3/2:ℝ)^(hits (endpoint k) (width k)) := one_le_pow₀ (by norm_num)
  unfold observed
  linarith

private theorem bounded : BddBelow (Set.range observed) := by
  refine ⟨0,?_⟩
  rintro _ ⟨k,rfl⟩
  exact positive_floor k

theorem zero_iff_sterile (k : ℕ) : observed k=0 ↔ width (k+1)=0 := by
  unfold observed
  rw [zero_iff,end_eq,children]
  have le := even_mono (forward k)
  omega

theorem half_iff_live (k : ℕ) : 1/2≤observed k ↔ 0<width (k+1) := by
  unfold observed
  rw [half_iff,end_eq,children]
  have le := even_mono (forward k)
  omega

private theorem initial : observed 0=1/2 := by
  change drift 0 1=1/2
  rw [step,empty]
  norm_num [MahlerQuarter.evenBit,MahlerOrbit.p,height]

/-- A one-time first failure becomes an identically zero sequence of
generation observations from that point onward. -/
theorem eventually_zero_of_halts (halt : ∃ n, haltedBy n 8) :
    ∃ K, ∀ j, observed (K+j)=0 := by
  obtain ⟨K,_,hit⟩ := halts_iff_sterile.mp halt
  have first := (sterile_iff K).mpr hit
  refine ⟨K,?_⟩
  intro j
  apply (zero_iff_sterile _).mpr
  induction j with
  | zero => simpa using first
  | succ j ih =>
    apply (sterile_iff _).mpr
    change width (K+j+1)≤_
    rw [ih]
    exact Nat.zero_le _

/-- The observable takes two possible global infima, separated by one half.
In both cases the corresponding infimum is attained at a finite generation. -/
theorem minimum_of_halts (halt : ∃ n, haltedBy n 8) : minimumValue=0 := by
  obtain ⟨K,tail⟩ := eventually_zero_of_halts halt
  have z : observed K=0 := by simpa using tail 0
  have up : minimumValue≤observed K := ciInf_le bounded K
  exact le_antisymm (up.trans_eq z) (le_ciInf positive_floor)

theorem minimum_of_survival (safe : ∀ n, ¬haltedBy n 8) : minimumValue=1/2 := by
  have lower (k : ℕ) : 1/2≤observed k := by
    apply (half_iff_live k).mpr
    by_contra! no
    have fail := (sterile_first (show width (k+1)=0 by omega)).1
    exact safe (endpoint (k+1)) ⟨_,le_rfl,fail⟩
  have up : minimumValue≤observed 0 := ciInf_le bounded 0
  exact le_antisymm (up.trans_eq initial) (le_ciInf lower)

theorem halts_iff_zero_minimum : (∃ n, haltedBy n 8) ↔ minimumValue=0 := by
  refine ⟨minimum_of_halts,?_⟩
  intro eq
  by_contra none
  have pos := minimum_of_survival (not_exists.mp none)
  linarith

#print axioms zero_iff_sterile
#print axioms eventually_zero_of_halts
#print axioms minimum_of_halts
#print axioms minimum_of_survival
#print axioms halts_iff_zero_minimum

end Antihydra.GenerationMinimum
