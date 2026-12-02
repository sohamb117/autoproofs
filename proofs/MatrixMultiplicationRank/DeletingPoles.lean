import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Finite

/-! Consequences of the full tensor equality in an integral tensor lattice.
Apply the lemmas to the additive group of tensor entries and its lattice,
or to their images in the quotient by that lattice. -/
namespace MatrixRank.DeletingPoles

variable {G I : Type*} [AddCommGroup G] [DecidableEq I]

theorem only_one_mem (L : AddSubgroup G) (s : Finset I) (i : I) (hi : i ∈ s)
    (u : I → G) (hT : ∑ j ∈ s, u j ∈ L) (hrest : ∀ j ∈ s.erase i, u j ∈ L) :
    u i ∈ L := by
  have hr : ∑ j ∈ s.erase i, u j ∈ L := L.sum_mem hrest
  have h := L.sub_mem hT hr
  rw [← Finset.add_sum_erase s u hi] at h
  simpa using h

/-- In the quotient by the lattice, the complement must cancel the entire polar class
of the omitted term if its companions and the target are integral. -/
theorem complement_class (omitted face outside target : G)
    (heq : omitted + face + outside = target) (hface : face = 0) (htarget : target = 0) :
    outside = -omitted := by
  rw [hface, add_zero, htarget] at heq
  exact eq_neg_of_add_eq_zero_right heq

#print axioms only_one_mem
#print axioms complement_class
end MatrixRank.DeletingPoles
