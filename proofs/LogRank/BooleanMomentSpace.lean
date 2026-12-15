import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Real.Basic

/-! The real spaces of Boolean monomial evaluations of bounded degree. -/
namespace LogRank.BooleanMomentSpace
open Finset Submodule
variable {I Y : Type*}

noncomputable section

def mono (p : Y→Finset I) (s : Finset I) : Y→ℝ := by
  classical
  exact fun y ↦ if s⊆p y then 1 else 0

def degreeSpace (p : Y→Finset I) (k : ℕ) : Submodule ℝ (Y→ℝ) :=
  span ℝ {v | ∃ s : Finset I, s.card≤k ∧ v=mono p s}

theorem mem (p : Y→Finset I) (s : Finset I) (k : ℕ) (h : s.card≤k) : mono p s∈degreeSpace p k :=
  subset_span ⟨s,h,rfl⟩

@[simp] theorem empty (p : Y→Finset I) : mono p ∅=1 := by
  classical
  ext
  simp [mono]

theorem union [DecidableEq I] (p : Y→Finset I) (s t : Finset I) :
    mono p (s∪t)=mono p s * mono p t := by
  classical
  ext y
  by_cases hs:s⊆p y <;> by_cases ht:t⊆p y <;> simp [mono,hs,ht,Finset.union_subset_iff]

end
end LogRank.BooleanMomentSpace
